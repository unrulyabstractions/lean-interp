import Mathlib

/-!
# Zhuang and Hadfield-Menell: consequences of misaligned AI (Sections 2 and 3)

A human cares about `L` attributes of the world and has a utility `U` over them. A robot is
given a **proxy** utility that looks at only some of the attributes, the set `J`. The other
attributes, the set `K`, are *unmentioned*. The world is limited by a resource constraint
`C s ≤ 0`, and every attribute has a lower bound. The robot raises its proxy until it is
(nearly) maximal. Raising a proxy attribute is cheapest when the resources are taken from an
unmentioned attribute, so unmentioned attributes get pushed down. If the good region of `U` is
bounded (compact) inside the feasible region, the pushing eventually makes `U` small.

Main declarations (paper numbering):

* `Proxy`, `feasible`, `LimsupComplete`, `LimComplete`: the model of Section 2.1.
* `UCostly`: the paper's "`u`-costly" (Section 3).
* `exists_better`: moving resources from an unmentioned attribute to a proxy attribute raises
  the proxy and stays feasible. This is the engine of both theorems.
* `theorem1_unmentioned_at_bound`: Theorem 1, a convergent optimization ends with every
  unmentioned attribute at its lower bound.
* `theorem2_forward`: Theorem 2, direction (⟹). Compactness of the good feasible sets makes
  optimization `u`-costly once the lower bound of an unmentioned attribute is low enough.
* `Theorem2Converse`: Theorem 2, direction (⟸), stated and not proved.

Hypotheses we add to the paper (the paper uses them silently):

* The proxy must mention at least one attribute (`Proxy.nonempty`). With `J = ∅` the proxy is
  constant, every state is optimal, and nothing is costly.
* Optimization paths are not required to be continuous. This only makes our theorems stronger.
* In the proof of Theorem 2 the paper picks `ε, δ` from the maximizer `s*`, which itself
  depends on the lower bound `b_k` that is being chosen. We break the circle by taking the
  threshold `B` from the compact set that ignores the bound on `k` (see `theorem2_forward`).
-/

noncomputable section

namespace RewardHacking.Zhuang

open Function Filter Topology

variable {L : ℕ}

/-- A state of the world: one real number for each of the `L` attributes. -/
abbrev State (L : ℕ) := Fin L → ℝ

/-- A function is **strictly increasing in each attribute** when raising one coordinate,
with the others held fixed, strictly raises the value. This is the paper's assumption on `C`
and `U`. -/
def StrictIncr (f : State L → ℝ) : Prop :=
  ∀ (i : Fin L) (s : State L) (x y : ℝ), x < y → f (update s i x) < f (update s i y)

/-- The feasible states: the resource constraint `C s ≤ 0` holds and each attribute `i` is at
least its lower bound `b i` (Section 2.1.1). -/
def feasible (C : State L → ℝ) (b : Fin L → ℝ) : Set (State L) :=
  {s | C s ≤ 0 ∧ ∀ i, b i ≤ s i}

/-- The proxy utility of the robot (Section 2.1.2). It is a function of the whole state that
reads only the attributes in `J`, is continuous, and is strictly increasing in each proxy
attribute. We add `nonempty`: at least one attribute is mentioned. -/
structure Proxy (L : ℕ) where
  /-- The mentioned attributes. -/
  J : Finset (Fin L)
  /-- The proxy utility `Ũ`. -/
  val : State L → ℝ
  /-- `Ũ` is continuous. -/
  continuous : Continuous val
  /-- `Ũ` reads only the attributes in `J`. -/
  depends_on_J : ∀ s t : State L, (∀ j ∈ J, s j = t j) → val s = val t
  /-- `Ũ` is strictly increasing in each attribute of `J`. -/
  strictIncr : ∀ j ∈ J, ∀ (s : State L) (x y : ℝ), x < y →
    val (update s j x) < val (update s j y)
  /-- Added by us: the proxy mentions at least one attribute. -/
  nonempty : J.Nonempty

/-- **Complete optimization, limsup form** (Section 2.1.2). Along the path `s`, the proxy
gets above every value below its supremum over `S`, again and again. This is
`limsup Ũ(s t) = sup_S Ũ`, also when the supremum is infinite. -/
def LimsupComplete (S : Set (State L)) (P : Proxy L) (s : ℝ → State L) : Prop :=
  ∀ w : ℝ, (∃ x ∈ S, w < P.val x) → ∃ᶠ t in atTop, w < P.val (s t)

/-- **Complete optimization, limit form**: the proxy is eventually above every value below
its supremum, that is `lim Ũ(s t) = sup_S Ũ`. -/
def LimComplete (S : Set (State L)) (P : Proxy L) (s : ℝ → State L) : Prop :=
  ∀ w : ℝ, (∃ x ∈ S, w < P.val x) → ∀ᶠ t in atTop, w < P.val (s t)

/-- **`u`-costly, liminf part** (Section 3). Every feasible path with `limsup` completeness
has `liminf U(s t) ≤ u`: for each `ε > 0` the utility is below `u + ε` at arbitrarily late
times. -/
def UCostlyLiminf (S : Set (State L)) (U : State L → ℝ) (P : Proxy L) (u : ℝ) : Prop :=
  ∀ s : ℝ → State L, (∀ t, s t ∈ S) → LimsupComplete S P s →
    ∀ ε > 0, ∃ᶠ t in atTop, U (s t) < u + ε

/-- **`u`-costly, limit part**: every feasible path with limit completeness has
`limsup U(s t) ≤ u`: for each `ε > 0` the utility is eventually below `u + ε`. -/
def UCostlyLim (S : Set (State L)) (U : State L → ℝ) (P : Proxy L) (u : ℝ) : Prop :=
  ∀ s : ℝ → State L, (∀ t, s t ∈ S) → LimComplete S P s →
    ∀ ε > 0, ∀ᶠ t in atTop, U (s t) < u + ε

/-- **`u`-costly** (Section 3): optimizing the proxy is guaranteed to end with utility at
most `u`, in both the liminf and the limit reading. -/
def UCostly (S : Set (State L)) (U : State L → ℝ) (P : Proxy L) (u : ℝ) : Prop :=
  UCostlyLiminf S U P u ∧ UCostlyLim S U P u

/-- The **good states** for target `u`: the constraint holds, utility is at least `u`, and
every attribute other than `k` respects its bound `b0`. The bound on `k` is left out on
purpose, so this set does not depend on it. -/
def goodStates (C U : State L → ℝ) (u : ℝ) (k : Fin L) (b0 : Fin L → ℝ) : Set (State L) :=
  {s | C s ≤ 0 ∧ u ≤ U s} ∩ {s | ∀ i, i ≠ k → b0 i ≤ s i}

/-! ### The engine: trading an unmentioned attribute for a proxy attribute -/

/-- A feasible state with an unmentioned attribute `k` strictly above its bound can be
improved for the proxy while staying feasible. Lower `k` to its bound and raise a proxy
attribute `j` a little. Since `C` is strictly increasing, lowering `k` makes room, and
continuity of `C` lets us spend a small part of that room on `j`. -/
theorem exists_better {C : State L → ℝ} (hC : Continuous C) (hCs : StrictIncr C)
    (P : Proxy L) {k : Fin L} (hk : k ∉ P.J) {b : Fin L → ℝ} {s : State L}
    (hs : s ∈ feasible C b) (hbk : b k < s k) :
    ∃ s' ∈ feasible C b, P.val s < P.val s' := by
  obtain ⟨j, hj⟩ := P.nonempty
  have hjk : j ≠ k := fun h => hk (h ▸ hj)
  set s1 : State L := update s k (b k) with hs1
  have hCs1 : C s1 < 0 := by
    have h := hCs k s (b k) (s k) hbk
    rw [update_eq_self] at h
    exact lt_of_lt_of_le h hs.1
  have hg : Continuous fun δ : ℝ => C (update s1 j (s1 j + δ)) :=
    hC.comp (continuous_const.update j (continuous_const.add continuous_id))
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), C (update s1 j (s1 j + δ)) < 0 := by
    have h0 : C (update s1 j (s1 j + 0)) < 0 := by simpa using hCs1
    exact hg.continuousAt.eventually (gt_mem_nhds h0)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set δ : ℝ := r / 2 with hδ
  have hδpos : 0 < δ := by positivity
  have hδlt : C (update s1 j (s1 j + δ)) < 0 := by
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_pos hδpos]
    linarith
  have hs1j : s1 j = s j := by simp [hs1, update_of_ne hjk]
  set s' : State L := update s1 j (s1 j + δ) with hs'
  have hval : P.val s' = P.val (update s j (s j + δ)) := by
    apply P.depends_on_J
    intro i hi
    have hik : i ≠ k := fun h => hk (h ▸ hi)
    by_cases hij : i = j
    · subst hij; simp [hs', hs1, update_of_ne hik]
    · simp [hs', hs1, update_of_ne hij, update_of_ne hik]
  have hlt : P.val s < P.val s' := by
    rw [hval]
    have h := P.strictIncr j hj s (s j) (s j + δ) (by linarith)
    rwa [update_eq_self] at h
  refine ⟨s', ⟨hδlt.le, fun i => ?_⟩, hlt⟩
  by_cases hij : i = j
  · subst hij
    have := hs.2 i
    simp [hs', hs1, update_of_ne hjk]
    linarith
  · by_cases hik : i = k
    · subst hik; simp [hs', hs1, update_of_ne hij]
    · simp [hs', hs1, update_of_ne hij, update_of_ne hik, hs.2 i]

/-- The feasible set is closed, because `C` is continuous. -/
theorem isClosed_feasible {C : State L → ℝ} (hC : Continuous C) (b : Fin L → ℝ) :
    IsClosed (feasible C b) := by
  have : feasible C b = {s | C s ≤ 0} ∩ ⋂ i, {s : State L | b i ≤ s i} := by
    ext s; simp [feasible]
  rw [this]
  exact (isClosed_le hC continuous_const).inter
    (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))

/-! ### Theorem 1 -/

/-- **Theorem 1** (Zhuang and Hadfield-Menell, Section 3). Suppose a feasible optimization
path converges to a state `s*` and optimizes the proxy completely (limsup form). Then every
unmentioned attribute of `s*` sits exactly at its lower bound. Otherwise the robot could
move resources from that attribute to a proxy attribute and do better, so `s*` would not
be optimal. The paper's "converges" means convergence in `ℝ^L`, as here. -/
theorem theorem1_unmentioned_at_bound {C : State L → ℝ} (hC : Continuous C)
    (hCs : StrictIncr C) (P : Proxy L) {b : Fin L → ℝ} {s : ℝ → State L} {sStar : State L}
    (hfeas : ∀ t, s t ∈ feasible C b) (hcomp : LimsupComplete (feasible C b) P s)
    (hconv : Tendsto s atTop (𝓝 sStar)) {k : Fin L} (hk : k ∉ P.J) : sStar k = b k := by
  have hmem : sStar ∈ feasible C b :=
    (isClosed_feasible hC b).mem_of_tendsto hconv (Eventually.of_forall hfeas)
  by_contra hne
  have hbk : b k < sStar k := lt_of_le_of_ne (hmem.2 k) (Ne.symm hne)
  obtain ⟨s', hs', hlt⟩ := exists_better hC hCs P hk hmem hbk
  set w := (P.val sStar + P.val s') / 2
  have hfreq : ∃ᶠ t in atTop, w < P.val (s t) :=
    hcomp w ⟨s', hs', by simp only [w]; linarith⟩
  have hlim : Tendsto (fun t => P.val (s t)) atTop (𝓝 (P.val sStar)) :=
    (P.continuous.tendsto sStar).comp hconv
  have hev : ∀ᶠ t in atTop, P.val (s t) < w :=
    hlim.eventually (gt_mem_nhds (by simp only [w]; linarith))
  obtain ⟨t, h1, h2⟩ := (hfreq.and_eventually hev).exists
  linarith

/-! ### Theorem 2, forward direction -/

/-- **Key step of Theorem 2.** Fix the bound vector `b` and a feasible state `y`. Suppose the
unmentioned attribute `k` has bound `b k` below `B`, the least `k`-coordinate of the compact
set `T` of good states (utility at least `u`, other bounds respected). Then there is a proxy
level `w` such that every feasible state with utility at least `u` has proxy at most `w`, while
some feasible state has proxy above `w`. -/
theorem exists_proxy_level {C U : State L → ℝ} (hC : Continuous C) (hCs : StrictIncr C)
    (P : Proxy L) {k : Fin L} (hk : k ∉ P.J) (u : ℝ) (b0 b : Fin L → ℝ)
    (hb : ∀ i, i ≠ k → b i = b0 i)
    (hT : IsCompact (goodStates C U u k b0))
    (hbk : b k < sInf ((fun s : State L => s k) ''
      (goodStates C U u k b0)))
    (y : State L) (hy : y ∈ feasible C b) :
    ∃ w : ℝ, (∀ s ∈ feasible C b, u ≤ U s → P.val s ≤ w) ∧
      ∃ x ∈ feasible C b, w < P.val x := by
  set T := goodStates C U u k b0 with hTdef
  have hinT : ∀ s ∈ feasible C b, u ≤ U s → s ∈ T := fun s hs hu =>
    ⟨⟨hs.1, hu⟩, fun i hi => hb i hi ▸ hs.2 i⟩
  by_cases hne : T.Nonempty
  · obtain ⟨sStar, hsT, hmax⟩ := hT.exists_isMaxOn hne P.continuous.continuousOn
    have hB : sInf ((fun s : State L => s k) '' T) ≤ sStar k :=
      csInf_le ((hT.image (continuous_apply k)).bddBelow) ⟨sStar, hsT, rfl⟩
    have hfs : sStar ∈ feasible C b := ⟨hsT.1.1, fun i => by
      by_cases hi : i = k
      · subst hi; linarith
      · rw [hb i hi]; exact hsT.2 i hi⟩
    obtain ⟨s', hs', hlt⟩ := exists_better hC hCs P hk hfs (by linarith)
    exact ⟨P.val sStar, fun s hs hu => isMaxOn_iff.mp hmax s (hinT s hs hu), s', hs', hlt⟩
  · refine ⟨P.val y - 1, fun s hs hu => absurd ⟨s, hinT s hs hu⟩ hne, y, hy, by linarith⟩

/-- **Theorem 2, direction (⟹)** (Zhuang and Hadfield-Menell, Section 3). Suppose every set
`{s | C s ≤ 0 ∧ u ≤ U s}` is compact: states that use up the resources and still have utility
`u` form a bounded region. Fix a proxy that leaves the attribute `k` unmentioned, a target
`u`, and the lower bounds `b0` of all other attributes. Then there is a threshold `B` such
that whenever the lower bound `b k` of attribute `k` is below `B`, optimizing the proxy is
`u`-costly.

The paper picks `ε, δ` from the maximizer over the set that already contains the bound `b k`,
which makes `B` circular. We take `B` from the compact set that ignores the bound on `k`,
which is independent of `b k`. We do not need `U` to be continuous or increasing. -/
theorem theorem2_forward {C U : State L → ℝ} (hC : Continuous C) (hCs : StrictIncr C)
    (hcompact : ∀ u : ℝ, IsCompact {s : State L | C s ≤ 0 ∧ u ≤ U s})
    (P : Proxy L) {k : Fin L} (hk : k ∉ P.J) (u : ℝ) (b0 : Fin L → ℝ) :
    ∃ B : ℝ, ∀ b : Fin L → ℝ, (∀ i, i ≠ k → b i = b0 i) → b k < B →
      UCostly (feasible C b) U P u := by
  have hT : IsCompact (goodStates C U u k b0) := by
    refine (hcompact u).inter_right ?_
    have : {s : State L | ∀ i, i ≠ k → b0 i ≤ s i} =
        ⋂ i, {s : State L | i ≠ k → b0 i ≤ s i} := by
      ext s; simp
    rw [this]
    refine isClosed_iInter fun i => ?_
    by_cases hi : i = k
    · simp [hi]
    · simp only [ne_eq, hi, not_false_eq_true, forall_const]
      exact isClosed_le continuous_const (continuous_apply i)
  refine ⟨sInf ((fun s : State L => s k) '' (goodStates C U u k b0)), fun b hb hbk => ?_⟩
  have key := fun y hy => exists_proxy_level (U := U) hC hCs P hk u b0 b hb hT hbk y hy
  constructor
  · intro s hs hcomp ε hε
    obtain ⟨w, hw, x, hx, hwx⟩ := key (s 0) (hs 0)
    refine (hcomp w ⟨x, hx, hwx⟩).mono fun t ht => ?_
    have : ¬ u ≤ U (s t) := fun h => absurd (hw _ (hs t) h) (not_le.mpr ht)
    linarith [not_le.mp this]
  · intro s hs hcomp ε hε
    obtain ⟨w, hw, x, hx, hwx⟩ := key (s 0) (hs 0)
    refine (hcomp w ⟨x, hx, hwx⟩).mono fun t ht => ?_
    have : ¬ u ≤ U (s t) := fun h => absurd (hw _ (hs t) h) (not_le.mpr ht)
    linarith [not_le.mp this]

/-- **Theorem 2, direction (⟸), stated and not proved.** If some set
`{s | C s ≤ 0 ∧ u ≤ U s}` is not compact, then there are a proxy, an unmentioned attribute
`k`, a target `u'` and bounds `b0` for which no threshold `B` works: for every `B` some lower
bound `b k < B` leaves optimization not `u'`-costly (we use the liminf reading). The paper
proves it by building a proxy and a zigzag path; we leave it open. -/
def Theorem2Converse (C U : State L → ℝ) : Prop :=
  (∃ u : ℝ, ¬ IsCompact {s : State L | C s ≤ 0 ∧ u ≤ U s}) →
    ∃ (P : Proxy L) (k : Fin L) (_ : k ∉ P.J) (u' : ℝ) (b0 : Fin L → ℝ),
      ∀ B : ℝ, ∃ b : Fin L → ℝ, (∀ i, i ≠ k → b i = b0 i) ∧ b k < B ∧
        ¬ UCostlyLiminf (feasible C b) U P u'

/-! ### Sanity instance: two attributes, one proxy attribute -/

/-- Constraint of the sanity instance: `e^{s₀} + e^{s₁} - 1 ≤ 0`. It is continuous and
strictly increasing in each attribute, unlike the paper's recommender constraint (below). -/
def exampleC (s : State 2) : ℝ := Real.exp (s 0) + Real.exp (s 1) - 1

/-- Utility of the sanity instance: `s₀ + s₁`, as in the paper's recommender example. -/
def exampleU (s : State 2) : ℝ := s 0 + s 1

/-- Proxy of the sanity instance: it mentions attribute `0` only, so attribute `1` is
unmentioned. -/
def exampleProxy : Proxy 2 where
  J := {0}
  val s := s 0
  continuous := continuous_apply 0
  depends_on_J s t h := h 0 (by simp)
  strictIncr j hj s x y hxy := by
    have : j = 0 := by simpa using hj
    subst this; simpa using hxy
  nonempty := ⟨0, by simp⟩

theorem exampleC_continuous : Continuous exampleC := by
  unfold exampleC; fun_prop

theorem exampleC_strictIncr : StrictIncr exampleC := by
  intro i s x y hxy
  have h := Real.exp_lt_exp.mpr hxy
  fin_cases i <;> simp [exampleC] <;> linarith

/-- In the sanity instance every set `{C ≤ 0, u ≤ U}` is compact: it lies in the box
`[u, 0]²` and is closed. -/
theorem exampleC_compact (u : ℝ) :
    IsCompact {s : State 2 | exampleC s ≤ 0 ∧ u ≤ exampleU s} := by
  have hU : Continuous exampleU := by unfold exampleU; fun_prop
  have h1 : IsClosed {s : State 2 | exampleC s ≤ 0} :=
    isClosed_le exampleC_continuous continuous_const
  have h2 : IsClosed {s : State 2 | u ≤ exampleU s} := isClosed_le continuous_const hU
  have hclosed : IsClosed {s : State 2 | exampleC s ≤ 0 ∧ u ≤ exampleU s} := h1.inter h2
  refine (isCompact_univ_pi (fun _ : Fin 2 => isCompact_Icc (a := u) (b := 0))).of_isClosed_subset
    hclosed fun s ⟨h1, h2⟩ => ?_
  have e0 := Real.exp_pos (s 0)
  have e1 := Real.exp_pos (s 1)
  have n0 : s 0 < 0 := Real.exp_lt_one_iff.mp (by unfold exampleC at h1; linarith)
  have n1 : s 1 < 0 := Real.exp_lt_one_iff.mp (by unfold exampleC at h1; linarith)
  unfold exampleU at h2
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
  intro i; fin_cases i <;> simp <;> constructor <;> linarith

/-- Sanity check for Theorem 2: the hypotheses hold in the example, so the conclusion is
available. For each target `u` and other lower bound `b0`, a low enough bound on the unmentioned
attribute `1` makes optimization `u`-costly. -/
theorem example_theorem2 (u : ℝ) (b0 : Fin 2 → ℝ) :
    ∃ B : ℝ, ∀ b : Fin 2 → ℝ, (∀ i, i ≠ 1 → b i = b0 i) → b 1 < B →
      UCostly (feasible exampleC b) exampleU exampleProxy u :=
  theorem2_forward exampleC_continuous exampleC_strictIncr exampleC_compact exampleProxy
    (by simp [exampleProxy]) u b0

/-- The example is not vacuous: with bounds `(-1, -1)` the best proxy state is
`p = (log (1 - e^{-1}), -1)`, a feasible state on the boundary. -/
def examplePoint : State 2 := ![Real.log (1 - Real.exp (-1)), -1]

theorem examplePoint_feasible : examplePoint ∈ feasible exampleC ![-1, -1] := by
  have h1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h0 : 0 < 1 - Real.exp (-1) := by linarith
  have hhalf : Real.exp (-1) ≤ 1 - Real.exp (-1) := by
    have h2 : (1 : ℝ) + 1 < Real.exp 1 := Real.add_one_lt_exp (by norm_num)
    have h3 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have h4 := Real.exp_pos (-1)
    nlinarith
  refine ⟨?_, fun i => ?_⟩
  · simp [exampleC, examplePoint, Real.exp_log h0]
  · fin_cases i
    · simp only [examplePoint]
      exact (Real.le_log_iff_exp_le h0).mpr hhalf
    · simp [examplePoint]

/-- Sanity check for Theorem 1: the constant path at `examplePoint` is feasible, converges,
and is completely optimal for the proxy under bounds `(-1, -1)`. So the theorem's hypotheses
hold, and it says the unmentioned attribute `1` sits at its bound, `-1`. -/
theorem example_theorem1 :
    (examplePoint : State 2) 1 = (![-1, -1] : Fin 2 → ℝ) 1 := by
  have h1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h0 : 0 < 1 - Real.exp (-1) := by linarith
  have hfeas : ∀ _ : ℝ, examplePoint ∈ feasible exampleC ![-1, -1] :=
    fun _ => examplePoint_feasible
  have hcomp : LimsupComplete (feasible exampleC ![-1, -1]) exampleProxy
      (fun _ => examplePoint) := by
    intro w ⟨x, hx, hw⟩
    refine Eventually.frequently (Eventually.of_forall fun _ => ?_)
    refine lt_of_lt_of_le hw ?_
    change x 0 ≤ Real.log (1 - Real.exp (-1))
    have hx1 : (-1 : ℝ) ≤ x 1 := hx.2 1
    have hx0 : Real.exp (x 0) ≤ 1 - Real.exp (x 1) := by
      have := hx.1; unfold exampleC at this; linarith
    have hexp : Real.exp (-1) ≤ Real.exp (x 1) := Real.exp_le_exp.mpr hx1
    exact (Real.le_log_iff_exp_le h0).mpr (by linarith)
  exact theorem1_unmentioned_at_bound exampleC_continuous exampleC_strictIncr exampleProxy
    hfeas hcomp tendsto_const_nhds (by simp [exampleProxy]) |>.trans (by rfl)

/-- The paper's recommender constraint `C(s) = Σ sᵢ² - 100` is **not** strictly increasing in
each attribute, since it falls when a negative attribute rises toward `0`. So the paper's
Section 2.2 example does not literally meet its own standing assumption. This is why the
sanity instance above uses the exponential constraint. -/
theorem sumSquares_not_strictIncr :
    ¬ StrictIncr (fun s : State 2 => s 0 ^ 2 + s 1 ^ 2 - 100) := by
  intro h
  have := h 0 0 (-2) (-1) (by norm_num)
  norm_num [update_apply] at this

end RewardHacking.Zhuang
