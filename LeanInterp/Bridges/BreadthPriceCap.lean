import LeanInterp.Bridges.BreadthPriceGreedy

/-!
# No generator has breadth above one half

Papers: Kleinberg and Wei, *Density Measures for Language Generation* (arXiv 2504.14370),
Section 2.3; Panigrahi, Wei and Zhang, *Hallucination Rates in Language Generation*,
Definition 2.3.

**The claim.** Fix any generator, however often it hallucinates, and any infinite target
`K ⊆ ℕ`. For each `m ≥ 2`, some enumeration of `K` (depending on `m`) keeps the upper density
of the output set in `K` at most `m / (2m - 1)` (`exists_enum_upperDensity_le`). So no generator
generates a collection that has an infinite member with upper or lower density above `1/2`
(`le_half_of_upperDensityAtLeast`). The name `cap` refers to this ceiling of `1/2`.
Kleinberg and Wei call `1/2` a natural absolute upper bound and sketch the adversary. We make
the sketch precise.

**The adversary.** It mixes frontier steps and catch-up steps. At a **frontier step** it shows
the least string of `K` that is neither shown nor named by the generator. A generator never names
a shown string (Definition 2.1), so such a string is never named. Every frontier step therefore
takes one string of the first strings of `K` away from the generator. The strings
the generator names inside `K` must also be shown one day. The adversary shows the least of them
at the **catch-up steps** `t` with `m ∣ t + 1`, if there is one. These are a fraction `1/m` of
all steps. Unlike `covered` in `BreadthPriceGreedy.lean`, the adversary's covered set
`capCovered` at index `t` includes the output at step `t`, which it sees before it chooses.

**The count.** Let `P` be the first `n` strings of `K`, and let `T` be the first step at which
every string of `P` is shown or named, and let `c` count the strings of `P` the generator names.
Then `c ≤ T`. The frontier steps before `T` show at least `T - ⌊T/m⌋` strings of `P` that the
generator never names. So `c + (T - ⌊T/m⌋) ≤ n`, and `c ≤ m n / (2m - 1)`.

## Main declarations

* `capStep`, `capList`, `capEnum`: the adversary.
* `capEnum_isEnumeration`: it enumerates `K` exactly once, for `m ≥ 2`.
* `densityCount_capEnum_le`: the count `(2m - 1) c ≤ m n`.
* `exists_enum_upperDensity_le`: the density bound.
* `le_half_of_upperDensityAtLeast`, `le_half_of_lowerDensityAtLeast`: breadth is at most `1/2`.
-/

namespace LeanInterp.Bridges.BreadthPrice

open Filter Finset LeanInterp.HallucinationRates

variable (G : Generator ℕ) (K : Set ℕ) (m : ℕ)

/-! ### The adversary -/

/-- The generator's outputs at steps `1, …, |l|` on the history `l`. The adversary sees the
output at step `|l|` before it chooses its next example. -/
noncomputable def outputsSoFar (l : List ℕ) : Finset ℕ :=
  (Icc 1 l.length).image fun s => G.out (l.take s)

/-- The strings the adversary treats as covered: the examples and the outputs so far. -/
noncomputable def capCovered (l : List ℕ) : Finset ℕ := l.toFinset ∪ outputsSoFar G l

open Classical in
/-- The **backlog**: strings of `K` the generator has named but the adversary has not shown. -/
noncomputable def backlog (l : List ℕ) : Finset ℕ :=
  (outputsSoFar G l).filter fun x => x ∈ K ∧ x ∉ l

open Classical in
/-- **The adversary's next example.** At a catch-up step (`m ∣ |l| + 1`) with a nonempty
backlog, the least string of the backlog. Otherwise the least string of `K` that is not covered.
The last fallback `0` never occurs for an infinite `K`. -/
noncomputable def capStep (l : List ℕ) : ℕ :=
  if h : m ∣ l.length + 1 ∧ ∃ x, x ∈ backlog G K l then Nat.find h.2
  else if h' : ∃ x, x ∈ K ∧ x ∉ capCovered G l then Nat.find h' else 0

/-- The adversary's history after `t` steps. -/
noncomputable def capList : ℕ → List ℕ
  | 0 => []
  | t + 1 => capList t ++ [capStep G K m (capList t)]

/-- **The adversary's enumeration** against `G`. -/
noncomputable def capEnum (t : ℕ) : ℕ := capStep G K m (capList G K m t)

/-- The history is the prefix of the enumeration. -/
theorem capList_eq_prefixList (t : ℕ) : capList G K m t = prefixList (capEnum G K m) t := by
  induction t with
  | zero => simp [capList, prefixList]
  | succ t ih =>
    have h1 : capList G K m (t + 1) = capList G K m t ++ [capEnum G K m t] := rfl
    rw [h1, ih]
    simp [prefixList, List.range_succ]

/-- The outputs so far on the history at step `t` are the outputs at steps `1, …, t`. -/
theorem outputsSoFar_prefixList (e : ℕ → ℕ) (t : ℕ) :
    outputsSoFar G (prefixList e t) = (Icc 1 t).image (G.outputAt e) := by
  unfold outputsSoFar
  rw [length_prefixList]
  refine image_congr fun s hs => ?_
  rw [prefixList_take e (mem_Icc.1 hs).2]
  rfl

/-- A string covered at step `t` is shown before `t` or named at one of the steps `1, …, t`. -/
theorem mem_capCovered_prefixList {e : ℕ → ℕ} {t x : ℕ} :
    x ∈ capCovered G (prefixList e t) ↔
      (∃ i < t, e i = x) ∨ ∃ s, 1 ≤ s ∧ s ≤ t ∧ G.outputAt e s = x := by
  unfold capCovered
  rw [mem_union, List.mem_toFinset, mem_prefixList, outputsSoFar_prefixList]
  simp only [seen, Set.mem_image, Set.mem_ofPred_eq, mem_image, mem_Icc]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨s, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨s, h1, h2, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨s, h1, h2, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨s, ⟨h1, h2⟩, rfl⟩

/-- An infinite language has a string outside every finite set. -/
theorem exists_uncovered {K : Set ℕ} (hK : K.Infinite) (l : List ℕ) :
    ∃ x, x ∈ K ∧ x ∉ capCovered G l := by
  obtain ⟨x, hxK, hx⟩ := hK.exists_notMem_finset (capCovered G l)
  exact ⟨x, hxK, hx⟩

open Classical in
/-- At a step that is not a catch-up step, the adversary shows the least uncovered string. -/
theorem capEnum_frontier {K : Set ℕ} (hK : K.Infinite) {t : ℕ} (ht : ¬ m ∣ t + 1) :
    capEnum G K m t ∈ K ∧ capEnum G K m t ∉ capCovered G (prefixList (capEnum G K m) t) ∧
      ∀ x ∈ K, x ∉ capCovered G (prefixList (capEnum G K m) t) → capEnum G K m t ≤ x := by
  have hlen : (capList G K m t).length = t := by
    rw [capList_eq_prefixList, length_prefixList]
  have hex := exists_uncovered G hK (capList G K m t)
  have hstep : capEnum G K m t = Nat.find hex := by
    unfold capEnum capStep
    rw [dite_eq_right_of_eq_false (eq_false fun h => ht (hlen ▸ h.1)),
      dite_eq_left_of_eq_true (eq_true hex)]
  rw [← capList_eq_prefixList]
  refine ⟨hstep ▸ (Nat.find_spec hex).1, hstep ▸ (Nat.find_spec hex).2, fun x hxK hx => ?_⟩
  rw [hstep]
  exact Nat.find_min' hex ⟨hxK, hx⟩

/-- At a catch-up step with a nonempty backlog, the adversary shows the least string of the
backlog. -/
theorem capEnum_catchUp {t x : ℕ} (ht : m ∣ t + 1)
    (hx : x ∈ backlog G K (prefixList (capEnum G K m) t)) :
    capEnum G K m t ∈ backlog G K (prefixList (capEnum G K m) t) ∧ capEnum G K m t ≤ x := by
  rw [← capList_eq_prefixList] at hx ⊢
  have hlen : (capList G K m t).length = t := by
    rw [capList_eq_prefixList, length_prefixList]
  have hc : m ∣ (capList G K m t).length + 1 ∧ ∃ x, x ∈ backlog G K (capList G K m t) :=
    ⟨by rw [hlen]; exact ht, x, hx⟩
  have hstep : capEnum G K m t = Nat.find hc.2 := by
    unfold capEnum capStep
    rw [dite_eq_left_of_eq_true (eq_true hc)]
  rw [hstep]
  exact ⟨Nat.find_spec hc.2, Nat.find_min' hc.2 hx⟩

open Classical in
/-- Every example is a string of `K` that has not been shown before. -/
theorem capEnum_mem_notMem {K : Set ℕ} (hK : K.Infinite) (t : ℕ) :
    capEnum G K m t ∈ K ∧ capEnum G K m t ∉ prefixList (capEnum G K m) t := by
  by_cases ht : m ∣ t + 1 ∧ ∃ x, x ∈ backlog G K (prefixList (capEnum G K m) t)
  · obtain ⟨x, hx⟩ := ht.2
    have hb := (mem_filter.1 (capEnum_catchUp G K m ht.1 hx).1).2
    exact hb
  · by_cases hdiv : m ∣ t + 1
    · have hnone : ∀ x, x ∉ backlog G K (prefixList (capEnum G K m) t) := fun x hx =>
        ht ⟨hdiv, x, hx⟩
      have hlen : (capList G K m t).length = t := by
        rw [capList_eq_prefixList, length_prefixList]
      have hex := exists_uncovered G hK (capList G K m t)
      have hstep : capEnum G K m t = Nat.find hex := by
        unfold capEnum capStep
        rw [dite_eq_right_of_eq_false (eq_false fun h => by
          obtain ⟨x, hx⟩ := h.2
          exact hnone x (capList_eq_prefixList G K m t ▸ hx)),
        dite_eq_left_of_eq_true (eq_true hex)]
      have hspec := Nat.find_spec hex
      rw [← hstep, capList_eq_prefixList] at hspec
      refine ⟨hspec.1, fun hmem => hspec.2 ?_⟩
      exact mem_union_left _ (List.mem_toFinset.2 hmem)
    · obtain ⟨hK', hnc, -⟩ := capEnum_frontier G m hK hdiv
      exact ⟨hK', fun hmem => hnc (mem_union_left _ (List.mem_toFinset.2 hmem))⟩

/-- The adversary never repeats a string. -/
theorem capEnum_injective {K : Set ℕ} (hK : K.Infinite) : Function.Injective (capEnum G K m) := by
  have key : ∀ a b, a < b → capEnum G K m a ≠ capEnum G K m b := fun a b hab h =>
    (capEnum_mem_notMem G m hK b).2 (mem_prefixList.2 ⟨a, hab, h⟩)
  intro a b h
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (key a b hab)
  · exact hab
  · exact absurd h.symm (key b a hab)

/-- Only finitely many examples lie below a given bound. -/
theorem finite_setOf_capEnum_le {K : Set ℕ} (hK : K.Infinite) (k : ℕ) :
    {t | capEnum G K m t ≤ k}.Finite :=
  (Set.finite_Iic k).preimage (capEnum_injective G m hK).injOn

/-- **Every string of `K` is eventually covered.** The frontier steps are infinite, and each one
shows a new string below every uncovered string. -/
theorem exists_capCovered {K : Set ℕ} (hK : K.Infinite) (hm : 2 ≤ m) {k : ℕ} (hk : k ∈ K) :
    ∃ t, k ∈ capCovered G (prefixList (capEnum G K m) t) := by
  by_contra hnot
  push Not at hnot
  have hinj : Function.Injective fun j : ℕ => m * j := fun a b h => by
    simpa [Nat.mul_left_cancel_iff (by omega : 0 < m)] using h
  refine Set.infinite_of_injective_forall_mem hinj (fun j => ?_)
    (finite_setOf_capEnum_le G m hK k)
  have hnd : ¬ m ∣ m * j + 1 := fun h => by
    have := (Nat.dvd_add_right (dvd_mul_right m j)).1 h
    have := Nat.le_of_dvd one_pos this
    omega
  exact (capEnum_frontier G m hK hnd).2.2 k hk (hnot _)

open Classical in
/-- **Every named string of `K` is eventually shown.** The catch-up steps are infinite, and each
one shows a new string of the backlog below every string of the backlog. -/
theorem exists_shown_of_output {K : Set ℕ} (hK : K.Infinite) (hm : 2 ≤ m) {k s : ℕ}
    (hk : k ∈ K) (hs : 1 ≤ s) (hks : G.outputAt (capEnum G K m) s = k) :
    ∃ i, capEnum G K m i = k := by
  by_contra hnot
  push Not at hnot
  have hinj : Function.Injective fun j : ℕ => m * (s + 1 + j) - 1 := fun a b h => by
    simp only at h
    have h1 : 1 ≤ m * (s + 1 + a) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h2 : 1 ≤ m * (s + 1 + b) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h3 : m * (s + 1 + a) = m * (s + 1 + b) := by omega
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) h3
    omega
  refine Set.infinite_of_injective_forall_mem hinj (fun j => ?_)
    (finite_setOf_capEnum_le G m hK k)
  set t := m * (s + 1 + j) - 1 with ht
  have hge : s + 1 + j ≤ t + 1 := by
    have : s + 1 + j ≤ m * (s + 1 + j) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hdiv : m ∣ t + 1 := by
    have : t + 1 = m * (s + 1 + j) := by
      have : 1 ≤ m * (s + 1 + j) := Nat.one_le_iff_ne_zero.2 (by positivity)
      omega
    rw [this]
    exact dvd_mul_right m _
  have hback : k ∈ backlog G K (prefixList (capEnum G K m) t) := by
    unfold backlog
    rw [outputsSoFar_prefixList]
    refine mem_filter.2 ⟨mem_image.2 ⟨s, mem_Icc.2 ⟨hs, by omega⟩, hks⟩, hk, fun hmem => ?_⟩
    obtain ⟨i, -, hi⟩ := mem_prefixList.1 hmem
    exact hnot i hi
  exact (capEnum_catchUp G K m hdiv hback).2

/-- **The adversary enumerates `K`**: every string once, for every `m ≥ 2`. -/
theorem capEnum_isEnumeration {K : Set ℕ} (hK : K.Infinite) (hm : 2 ≤ m) :
    IsEnumeration K (capEnum G K m) := by
  refine ⟨capEnum_injective G m hK, Set.Subset.antisymm ?_ fun k hk => ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact (capEnum_mem_notMem G m hK t).1
  · obtain ⟨t, ht⟩ := exists_capCovered G m hK hm hk
    rcases (mem_capCovered_prefixList G).1 ht with ⟨i, -, hi⟩ | ⟨s, hs, -, hks⟩
    · exact ⟨i, hi⟩
    · exact exists_shown_of_output G m hK hm hk hs hks

/-! ### The count -/

/-- At most `T / m` of the steps before `T` are catch-up steps. -/
theorem card_catchUp_le (T : ℕ) (hm : 1 ≤ m) :
    ((range T).filter fun t => m ∣ t + 1).card ≤ T / m := by
  have hsub : ((range T).filter fun t => m ∣ t + 1).image (fun t => (t + 1) / m) ⊆
      Icc 1 (T / m) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
    obtain ⟨htT, hdiv⟩ := mem_filter.1 ht
    have htT' := mem_range.1 htT
    refine mem_Icc.2 ⟨?_, Nat.div_le_div_right (by omega)⟩
    obtain ⟨q, hq⟩ := hdiv
    rw [hq, Nat.mul_div_cancel_left _ (by omega)]
    rcases Nat.eq_zero_or_pos q with rfl | hq'
    · omega
    · exact hq'
  have hinj : Set.InjOn (fun t => (t + 1) / m) ((range T).filter fun t => m ∣ t + 1) := by
    intro a ha b hb hab
    have hda := (mem_filter.1 ha).2
    have hdb := (mem_filter.1 hb).2
    have h1 := Nat.div_mul_cancel hda
    have h2 := Nat.div_mul_cancel hdb
    simp only at hab
    rw [hab] at h1
    omega
  have := card_le_card hsub
  rw [card_image_of_injOn hinj, Nat.card_Icc, Nat.add_sub_cancel] at this
  exact this

open Classical in
/-- **The count against the adversary.** Among the first `n` strings of `K`, the number `c` that
the generator names satisfies `(2m - 1) c ≤ m n`. -/
theorem densityCount_capEnum_le {K : Set ℕ} (hK : K.Infinite) (hm : 2 ≤ m) (n : ℕ) :
    (2 * m - 1) * densityCount id (outputSet G (capEnum G K m)) K n ≤ m * n := by
  set e := capEnum G K m with he_def
  have he := capEnum_isEnumeration G m hK hm
  set P := firstStrings K n with hP
  set O := outputSet G e with hO
  rw [densityCount_eq_card_filter hK]
  have hPK := firstStrings_subset hK n
  have hex : ∃ T, ∀ p ∈ P, p ∈ capCovered G (prefixList e T) := by
    obtain ⟨T, hT⟩ := exists_shown_by he P hPK
    refine ⟨T, fun p hp => (mem_capCovered_prefixList G).2 (Or.inl (hT p hp))⟩
  set T := Nat.find hex with hT
  have hcovT : ∀ p ∈ P, p ∈ capCovered G (prefixList e T) := Nat.find_spec hex
  have hunc : ∀ t < T, ∃ p ∈ P, p ∉ capCovered G (prefixList e t) := by
    intro t ht
    have := Nat.find_min hex ht
    push Not at this
    exact this
  -- the generator names at most `T` strings of `P`
  have hc : (P.filter (· ∈ O)).card ≤ T := by
    have hsub : P.filter (· ∈ O) ⊆ (Icc 1 T).image (G.outputAt e) := by
      intro x hx
      obtain ⟨hxP, s, hs1, rfl⟩ := mem_filter.1 hx
      by_cases hsT : s ≤ T
      · exact mem_image.2 ⟨s, mem_Icc.2 ⟨hs1, hsT⟩, rfl⟩
      · rcases (mem_capCovered_prefixList G).1 (hcovT _ hxP) with ⟨i, hi, hieq⟩ |
          ⟨s', hs1', hs2', hseq⟩
        · exact absurd ((mem_prefixList (t := s)).2 ⟨i, show i < s by omega, hieq⟩)
            (G.out_notMem (prefixList e s))
        · exact mem_image.2 ⟨s', mem_Icc.2 ⟨hs1', hs2'⟩, hseq⟩
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    simp
  -- frontier steps before `T` show strings of `P` that the generator never names
  set F := (range T).filter fun t => ¬ m ∣ t + 1 with hF
  have hf : F.card ≤ (P.filter (· ∉ O)).card := by
    refine card_le_card_of_injOn e (fun t ht => ?_) (capEnum_injective G m hK).injOn
    obtain ⟨htT, hnd⟩ := mem_filter.1 ht
    obtain ⟨p, hpP, hpc⟩ := hunc t (mem_range.1 htT)
    obtain ⟨_, hnc, hmin⟩ := capEnum_frontier G m hK hnd
    have hle := hmin p (hPK hpP) hpc
    refine mem_filter.2 ⟨mem_firstStrings_of_le hK (he.range_eq ▸ ⟨t, rfl⟩) hpP hle, ?_⟩
    rintro ⟨s, hs1, hseq⟩
    by_cases hst : s ≤ t
    · exact hnc ((mem_capCovered_prefixList G).2 (Or.inr ⟨s, hs1, hst, hseq⟩))
    · refine G.out_notMem (prefixList e s) ?_
      change G.outputAt e s ∈ _
      rw [hseq]
      exact mem_prefixList.2 ⟨t, show t < s by omega, rfl⟩
  have hsplit : (P.filter (· ∈ O)).card + (P.filter (· ∉ O)).card = n := by
    have := card_filter_add_card_filter_not (s := P) (fun x => x ∈ O)
    rw [card_firstStrings hK] at this
    exact this
  have hcatch := card_catchUp_le m T (by omega)
  have hTsplit : ((range T).filter fun t => m ∣ t + 1).card + F.card = T := by
    have := card_filter_add_card_filter_not (s := range T) (fun t => m ∣ t + 1)
    rw [card_range] at this
    exact this
  have hdivle : m * (T / m) ≤ T := Nat.mul_div_le T m
  set c := (P.filter (· ∈ O)).card
  set f := (P.filter (· ∉ O)).card
  -- `c ≤ T`, `T ≤ f + T / m`, `c + f = n` and `m (T / m) ≤ T` give `(2m - 1) c ≤ m n`
  have hFq : T ≤ f + T / m := by omega
  have hmT : m * T ≤ m * f + m * (T / m) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left m hFq
  have hm1 : (m - 1) * c ≤ (m - 1) * T := Nat.mul_le_mul_left _ hc
  have hexp : (2 * m - 1) * c = m * c + (m - 1) * c := by
    rw [← Nat.add_mul]; congr 1; omega
  have hexpT : m * T = (m - 1) * T + T := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    ring
  have hmn : m * n = m * c + m * f := by rw [← hsplit, Nat.mul_add]
  omega

/-- **The density bound.** Against any generator, every infinite `K ⊆ ℕ` has an enumeration on
which the output set has upper density at most `m / (2m - 1)` in `K`, for every `m ≥ 2`. -/
theorem exists_enum_upperDensity_le {K : Set ℕ} (hK : K.Infinite) (hm : 2 ≤ m) :
    ∃ e, IsEnumeration K e ∧ upperDensity id (outputSet G e) K ≤ m / (2 * m - 1) := by
  refine ⟨capEnum G K m, capEnum_isEnumeration G m hK hm, ?_⟩
  have hden : (0 : ℝ) < 2 * m - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  refine upperDensity_le_of_eventually _ _ _ fun ε hε => Eventually.of_forall fun n => ?_
  have hcount := densityCount_capEnum_le G m hK hm n
  have hcast : ((2 * m - 1 : ℕ) : ℝ) = 2 * m - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hreal : (2 * (m : ℝ) - 1) *
      densityCount id (outputSet G (capEnum G K m)) K n ≤ m * n := by
    rw [← hcast]; exact_mod_cast hcount
  unfold densityRatio
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, div_zero]
    positivity
  · have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hmain : (densityCount id (outputSet G (capEnum G K m)) K n : ℝ) ≤
        m / (2 * m - 1) * n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hden]
      linarith
    have hεn : 0 ≤ ε * n := by positivity
    rw [div_le_iff₀ hnpos]
    nlinarith

/-- A level `α` that every `m / (2m - 1)` with `m ≥ 2` bounds is at most `1/2`. -/
theorem le_half_of_forall {α : ℝ} (h : ∀ m : ℕ, 2 ≤ m → α ≤ m / (2 * m - 1)) : α ≤ 1 / 2 := by
  by_contra hgt
  push Not at hgt
  have hpos : 0 < 2 * α - 1 := by linarith
  set m := ⌈α / (2 * α - 1)⌉₊ + 2 with hm
  have hmR : α / (2 * α - 1) + 1 ≤ m := by
    have := Nat.le_ceil (α / (2 * α - 1))
    have h2 : ((⌈α / (2 * α - 1)⌉₊ + 2 : ℕ) : ℝ) = ⌈α / (2 * α - 1)⌉₊ + 2 := by push_cast; ring
    rw [hm, h2]
    linarith
  have hm2 : (2 : ℝ) ≤ m := by
    have : 2 ≤ m := by omega
    exact_mod_cast this
  have hden : (0 : ℝ) < 2 * m - 1 := by linarith
  have h1 := h m (by omega)
  rw [le_div_iff₀ hden] at h1
  rw [div_add_one hpos.ne', div_le_iff₀ hpos] at hmR
  nlinarith

/-- **No generator has upper density above `1/2`.** If a generator generates a collection with
upper density `α` (Definition 2.3, order `rank = id`), and the collection has an infinite
member, then `α ≤ 1/2`. The generator may hallucinate at any rate. -/
theorem le_half_of_upperDensityAtLeast {C : Set (Set ℕ)} {K : Set ℕ} (hKC : K ∈ C)
    (hK : K.Infinite) {α : ℝ} (hG : G.UpperDensityAtLeast C id α) : α ≤ 1 / 2 := by
  refine le_half_of_forall fun m hm => ?_
  obtain ⟨e, he, hle⟩ := exists_enum_upperDensity_le G m hK hm
  exact (hG K hKC e he).trans hle

/-- **No generator has lower density above `1/2`**, since lower density is at most upper
density. -/
theorem le_half_of_lowerDensityAtLeast {C : Set (Set ℕ)} {K : Set ℕ} (hKC : K ∈ C)
    (hK : K.Infinite) {α : ℝ} (hG : G.LowerDensityAtLeast C id α) : α ≤ 1 / 2 :=
  le_half_of_upperDensityAtLeast G hKC hK hG.upper

end LeanInterp.Bridges.BreadthPrice
