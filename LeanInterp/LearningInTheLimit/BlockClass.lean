import LeanInterp.LearningInTheLimit.Angluin
import LeanInterp.LearningInTheLimit.Robust

/-!
# Corrupted incomparability: the block class

Paper: Li, Han, Jiang, Gao, arXiv 2605.06211, Theorem 7.8 (second half).

**Plain intuition.** The class `ℋ_k` has members `A ∪ B_i`, where `A` is a common core and the
`B_i` are disjoint blocks of `k + 1` points. A text with at most `k` wrong examples can never show
a whole wrong block, because a wrong block has `k + 1` points and each shown point is one wrong
example. So the learner that names the first completed block succeeds: `ℋ_k ∈ k`-`TxtId`. But two
members are incomparable and miss a point `z` outside `A` and every block. A pair `{x, z}` joins
a point of the core to `z`, and a pair `{x, y}` joins a point of one block to a point of the other.
These pairs are valid for both members, so they form a shared contrastive presentation and
`ℋ_k ∉ CtrId`.

## Main declarations

* `blockClass A B`: the class `{A ∪ B i}`.
* `blockClass_txtIdentifiable`: `ℋ_k ∈ k`-`TxtId`.
* `blockClass_not_ctrIdentifiable`: `ℋ_k ∉ CtrId`, hence `ℋ_k ∉ k`-`CtrId`.
* `blockClass_nat`: a concrete instance over `ℕ` for every `k`.
-/

namespace LeanInterp.LearningInTheLimit

variable {X : Type*}

/-- The block class `ℋ_k` of Theorem 7.8: members `A ∪ B i`. -/
def blockClass (A : Set X) (B : ℕ → Set X) : Set (Set X) := Set.range fun i => A ∪ B i

/-- Hypotheses of the block construction: blocks of `k + 1` points, pairwise disjoint, and
disjoint from the core `A`. -/
structure BlockData (k : ℕ) (A : Set X) (B : ℕ → Set X) : Prop where
  /-- Each block has exactly `k + 1` points. -/
  card : ∀ i, (B i).encard = k + 1
  /-- Distinct blocks are disjoint. -/
  disj : Pairwise fun i j => Disjoint (B i) (B j)
  /-- Blocks avoid the core. -/
  core_disj : ∀ i, Disjoint A (B i)

/-- A block is finite. -/
theorem BlockData.finite {k : ℕ} {A : Set X} {B : ℕ → Set X} (h : BlockData k A B) (i : ℕ) :
    (B i).Finite :=
  Set.finite_of_encard_eq_coe (h.card i)

/-- A point of block `j` is not in the member `A ∪ B i` when `i ≠ j`. -/
theorem BlockData.not_mem {k : ℕ} {A : Set X} {B : ℕ → Set X} (h : BlockData k A B) {i j : ℕ}
    (hij : i ≠ j) {b : X} (hb : b ∈ B j) : b ∉ A ∪ B i := by
  rintro (hA | hB)
  · exact Set.disjoint_left.1 (h.core_disj j) hA hb
  · exact Set.disjoint_left.1 (h.disj hij.symm) hb hB |> fun f => f

/-- A `k`-corrupted text for `A ∪ B i` cannot show every point of another block `B j`, since each
shown point of `B j` is a wrong example and `B j` has `k + 1` points. -/
theorem BlockData.not_complete {k : ℕ} {A : Set X} {B : ℕ → Set X} (h : BlockData k A B)
    {i j : ℕ} (hij : j ≠ i) {e : ℕ → X} (he : IsCorruptedText k (A ∪ B i) e) (n : ℕ) :
    ¬ B j ⊆ seenAt e n := by
  intro hsub
  have hcov : B j ⊆ e '' {t | e t ∉ A ∪ B i} := by
    intro b hb
    obtain ⟨t, -, rfl⟩ := (mem_seenAt_iff e n b).1 (hsub hb)
    exact ⟨t, h.not_mem hij.symm hb, rfl⟩
  have h1 := Set.encard_le_encard hcov
  have h2 := Set.encard_image_le e {t | e t ∉ A ∪ B i}
  have h3 : ((k : ℕ∞) + 1) ≤ k := by
    have := (h.card j) ▸ (h1.trans (h2.trans he.wrong_le))
    exact this
  exact absurd h3 (not_le.2 (by exact_mod_cast Nat.lt_succ_self k))

open Classical in
/-- **Theorem 7.8, text side.** The block class is identifiable from `k`-corrupted texts: output
the member whose block is the first to be completely seen. -/
theorem blockClass_txtIdentifiable {k : ℕ} {A : Set X} {B : ℕ → Set X} (h : BlockData k A B) :
    TxtIdentifiable k (blockClass A B) := by
  let I : Identifier X X := fun l =>
    if hl : ∃ i, B i ⊆ {x | x ∈ l} then A ∪ B (Nat.find hl) else ∅
  refine ⟨I, ?_⟩
  rintro _ ⟨i₀, rfl⟩ e he
  have hsee : ∀ x ∈ B i₀, ∃ n, x ∈ seenAt e n := fun x hx =>
    exists_mem_seenAt (e := e) (K := Set.range e) rfl (he.covers (Or.inr hx))
  obtain ⟨N, hN⟩ := exists_seenAt_of_finite (h.finite i₀) hsee
  refine ⟨N, fun n hn => ?_⟩
  have hex : ∃ i, B i ⊆ {x | x ∈ streamPrefix e n} := ⟨i₀, hN n hn⟩
  have hfind : Nat.find hex = i₀ := by
    by_contra hne
    exact h.not_complete hne he n (Nat.find_spec hex)
  simp only [I, hex, ↓reduceDIte, hfind]

/-- A shared clean contrastive presentation of two distinct members of the block class. The pairs
are `{x, z}` for `x ∈ A`, and `{x, y}` for `x` in one chosen block and `y` in the other. -/
theorem BlockData.exists_shared [Countable X] {k : ℕ} {A : Set X} {B : ℕ → Set X}
    (h : BlockData k A B) {z : X} (hzA : z ∉ A) (hzB : ∀ i, z ∉ B i) {i j : ℕ} (hij : i ≠ j) :
    ∃ P : ℕ → Sym2 X, IsCtrPresentation 0 (A ∪ B i) P ∧ IsCtrPresentation 0 (A ∪ B j) P := by
  have hne : ∀ m, (B m).Nonempty := fun m => by
    rw [← Set.encard_pos, h.card m]
    exact_mod_cast Nat.succ_pos k
  obtain ⟨yi, hyi⟩ := hne i
  obtain ⟨yj, hyj⟩ := hne j
  let F : Bool → Set X := fun b => if b then A ∪ B i else A ∪ B j
  have hpart : ∀ x ∈ A ∪ B i ∪ (A ∪ B j), x ∈ pointsOf (commonCrossing F) := by
    intro x hx
    have hxA : x ∈ A → x ∈ pointsOf (commonCrossing F) := fun hxA =>
      ⟨s(x, z), fun b => by
        cases b <;> simp [F, Crosses, hxA, hzA, hzB], Sym2.mem_mk_left _ _⟩
    have hxi : x ∈ B i → x ∈ pointsOf (commonCrossing F) := fun hxi =>
      ⟨s(x, yj), fun b => by
        have a1 := h.not_mem hij hyj
        have a2 := h.not_mem hij.symm hxi
        cases b <;> simp_all [F, Crosses], Sym2.mem_mk_left _ _⟩
    have hxj : x ∈ B j → x ∈ pointsOf (commonCrossing F) := fun hxj =>
      ⟨s(x, yi), fun b => by
        have a1 := h.not_mem hij.symm hyi
        have a2 := h.not_mem hij hxj
        cases b <;> simp_all [F, Crosses], Sym2.mem_mk_left _ _⟩
    rcases hx with (hx | hx) | (hx | hx)
    exacts [hxA hx, hxi hx, hxA hx, hxj hx]
  have hne' : (A ∪ B i ∪ (A ∪ B j)).Nonempty := ⟨yi, Or.inl (Or.inr hyi)⟩
  obtain ⟨P, hP, hcov⟩ := (exists_covering_stream_iff (Set.to_countable _) hne').2 hpart
  refine ⟨P, isCtrPresentation_zero_iff.2 ⟨fun t => hP t true, ?_⟩,
    isCtrPresentation_zero_iff.2 ⟨fun t => hP t false, ?_⟩⟩
  · exact fun x hx => hcov x (Or.inl hx)
  · exact fun x hx => hcov x (Or.inr hx)

/-- **Theorem 7.8, contrastive side.** The block class is not identifiable from clean contrastive
presentations, hence not from `k`-corrupted ones. The hypothesis `hz` names a point outside the core
and every block. -/
theorem blockClass_not_ctrIdentifiable [Countable X] {k : ℕ} {A : Set X} {B : ℕ → Set X}
    (h : BlockData k A B) {z : X} (hzA : z ∉ A) (hzB : ∀ i, z ∉ B i) :
    ¬ CtrIdentifiable k (blockClass A B) := by
  intro hid
  have hne : (B 0).Nonempty := by
    rw [← Set.encard_pos, h.card 0]
    exact_mod_cast Nat.succ_pos k
  obtain ⟨y, hy⟩ := hne
  obtain ⟨P, hP0, hP1⟩ := h.exists_shared hzA hzB (zero_ne_one : (0 : ℕ) ≠ 1)
  refine not_identifiable_of_shared (C := blockClass A B) ⟨0, rfl⟩ ⟨1, rfl⟩ ?_ P hP0 hP1
    (hid.anti (Nat.zero_le k))
  intro heq
  have hy' : y ∈ A ∪ B 0 := Or.inr hy
  rw [show A ∪ B 0 = A ∪ B 1 from heq] at hy'
  exact h.not_mem (zero_ne_one : (0 : ℕ) ≠ 1).symm hy hy'

/-- The concrete block data over `ℕ`: the core is the multiples of `3`, and block `i` is the
`k + 1` numbers `3 ((k+1) i + j) + 1` with `j ≤ k`. Every residue class `2` avoids all of them. -/
def natBlock (k i : ℕ) : Set ℕ := (fun j => 3 * ((k + 1) * i + j) + 1) '' Set.Iio (k + 1)

/-- The core of the concrete block class: the multiples of `3`. -/
def natCore : Set ℕ := {n | n % 3 = 0}

/-- The concrete blocks satisfy the hypotheses of the block construction, for every `k`. -/
theorem natBlockData (k : ℕ) : BlockData k natCore (natBlock k) where
  card i := by
    have hinj : Function.Injective fun j : ℕ => 3 * ((k + 1) * i + j) + 1 := by
      intro a b hab
      simp only at hab
      omega
    rw [natBlock, hinj.encard_image, ← Finset.coe_range, Set.encard_coe_eq_coe_finsetCard]
    simp
  disj i j hij := by
    change Disjoint (natBlock k i) (natBlock k j)
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have ha' : a < k + 1 := ha
    have hb' : b < k + 1 := hb
    simp only at hab
    have h1 : (k + 1) * j + b = (k + 1) * i + a := by omega
    have h2 := congrArg (· / (k + 1)) h1
    simp only [Nat.mul_add_div (Nat.succ_pos k), Nat.div_eq_of_lt ha', Nat.div_eq_of_lt hb',
      add_zero] at h2
    exact hij h2.symm
  core_disj i := by
    rw [Set.disjoint_left]
    rintro n hn ⟨a, -, rfl⟩
    simp only [natCore, Set.mem_ofPred_eq] at hn
    omega

/-- **Theorem 7.8, one direction, concretely.** For every `k`, the block class over `ℕ` is in
`k`-`TxtId` but not in `k`-`CtrId`. -/
theorem blockClass_nat (k : ℕ) :
    TxtIdentifiable k (blockClass natCore (natBlock k)) ∧
      ¬ CtrIdentifiable k (blockClass natCore (natBlock k)) := by
  refine ⟨blockClass_txtIdentifiable (natBlockData k),
    blockClass_not_ctrIdentifiable (natBlockData k) (z := 2) (by simp [natCore]) ?_⟩
  rintro i ⟨a, -, ha⟩
  simp only at ha
  omega

/-- **Theorem 7.8 (corrupted incomparability).** For every `k ≥ 1` there are classes over `ℕ`
that separate `k`-`CtrId` and `k`-`TxtId` in both directions: the co-singleton class is in
`k`-`CtrId` but not `k`-`TxtId`, and the block class is in `k`-`TxtId` but not `k`-`CtrId`. -/
theorem corrupted_incomparable {k : ℕ} (hk : 1 ≤ k) :
    (CtrIdentifiable k (coSingletonClass ℕ) ∧ ¬ TxtIdentifiable k (coSingletonClass ℕ)) ∧
    (TxtIdentifiable k (blockClass natCore (natBlock k)) ∧
      ¬ CtrIdentifiable k (blockClass natCore (natBlock k))) :=
  ⟨⟨coSingleton_finCtrIdentifiable.ctrIdentifiable k,
    fun h => coSingleton_not_txtIdentifiable_one (h.anti hk)⟩, blockClass_nat k⟩

end LeanInterp.LearningInTheLimit
