import LeanInterp.NonLinearRepresentation.Construction

/-!
# Why the construction of Theorem 1 works (Sutter et al., Appendix F)

This file proves the three facts about the construction of `Construction.lean` that the proof of
Theorem 1 rests on. They correspond to the paper's induction over layers, with conditions ①, ②
and ③ of Appendix F.

* **Fresh activations exist** (`fresh_spec`, the paper's Definition 9 and Lemma 6). Each class `y`
  is predicted at uncountably many points of the last hidden layer, and only countably many are
  already used, so the deviating configurations can each get their own. With at most one input no
  configuration deviates.
* **Activations separate configurations** (`cPre_cPost_inj`, the paper's condition ③). Two
  reachable configurations whose activations at layer `ℓ` reach the same point of the last hidden
  layer agree up to layer `ℓ`. Tracking images in the last hidden layer lets us use Assumption 2 as
  printed: it is injectivity on inputs at layer `L`. The paper applies Assumption 2 to activations
  produced by interventions (steps 23 and 32 of Appendix F), which it does not cover.
* **The alignment map exists** (`phiC_spec`, the paper's Equations 29 and 34). Sending each
  activation to its target latent vector is a well-defined injective map on a countable set, so it
  extends to a bijection of `ℝ^{|ψ_ℓ|}`. We use `Cardinal.extend_function_of_lt`; the paper's
  procedure `extract_unused_rep` (Figure 7) can loop forever (see `ExtractUnusedRep.lean`).
* **Activations predict the right class** (`argmax_rest_cPost`, the paper's condition ②). From
  layer `ℓ` on, the network classifies the activation of a reachable configuration as the
  algorithm's output when the nodes up to layer `ℓ` keep their values.
-/

namespace NonLinearRepresentation

open Cardinal

variable {X Y Node : Type} {Val : Node → Type} {A : Algorithm X Y Node Val} {N : Network X Y}

/-- An activation is classified as at most one class: strict maximisers are unique. -/
theorem Network.eq_of_mem_strictSet {N : Network X Y} {ℓ : ℕ} {h : N.Hid ℓ} {y y' : Y}
    (hy : h ∈ N.strictSet ℓ y) (hy' : h ∈ N.strictSet ℓ y') : y = y' := by
  by_contra hne
  exact lt_asymm (hy y' (Ne.symm hne)) (hy' y hne)

namespace MatchableOrdering

variable (M : MatchableOrdering A N) [∀ η, Nonempty (Val η)]

/-! ## Fresh activations -/

omit [∀ η, Nonempty (Val η)] in
/-- **With at most one input, nothing deviates.** Every input-restricted intervention copies values
from runs on the same input, so it fixes every node to the value it already takes. -/
theorem runNodes_of_subsingleton [Subsingleton X] {J : AlgIntervention Y Val}
    (hJ : InputRestricted A.state J) (x : X) :
    A.runNodes x J = A.runNodes x AlgIntervention.none := by
  refine InputRestricted.induct (fun J ↦ ∀ x, A.runNodes x J = A.runNodes x AlgIntervention.none)
    (fun J ih x ↦ ?_) hJ x
  refine A.runNodes_of_fix_self fun η ↦ ?_
  cases hJη : J (some η) with
  | none => exact Or.inl rfl
  | some c =>
    obtain ⟨x', I', -, hI', hrun⟩ := ih (some η) c hJη
    refine Or.inr (congrArg some ?_)
    rw [← hrun, Algorithm.state_some, hI' x', Subsingleton.elim x' x]

omit [∀ η, Nonempty (Val η)] in
/-- With at most one input, no reachable configuration deviates at any layer. -/
theorem not_deviates_of_subsingleton [Subsingleton X] {ℓ : ℕ} {c : Config X Val}
    (hc : c ∈ A.reach) : ¬ M.Deviates ℓ c := by
  obtain ⟨J, hJ, hs⟩ := hc
  rintro ⟨η, -, hne⟩
  rw [hs, runNodes_of_subsingleton hJ] at hne
  exact hne (A.runNodes_of_none rfl)

/-- **Fresh activations exist** (Definition 9 and Lemma 6 of the paper). Either nothing deviates,
or every class has uncountably many images in the last hidden layer, of which only countably many
are already used. -/
theorem exists_freshSpec [Countable X] {ℓ : ℕ} (hL : ℓ ≤ N.L)
    (hS : Subsingleton X ∨ ∀ y, ¬ (N.fwd ℓ '' N.strictSet ℓ y).Countable)
    (p : Config X Val → N.Hid ℓ) : ∃ F, M.FreshSpec ℓ p F := by
  classical
  rcases hS with hX | hS
  · -- with at most one input the set of deviating configurations is empty
    refine ⟨fun _ ↦ 0, fun d hd ↦ ?_, fun d hd ↦ ?_⟩ <;>
    · obtain ⟨c, ⟨hc, hdev⟩, -⟩ := hd
      exact absurd hdev (M.not_deviates_of_subsingleton hc)
  have := M.finite_node
  have hdev : (M.devSet ℓ).Countable :=
    (A.reach_countable.mono (s₁ := {c | c ∈ A.reach ∧ M.Deviates ℓ c}) fun _ hc ↦ hc.1).image _
  have hbad : (N.fwd ℓ '' (p '' A.reach)).Countable := (A.reach_countable.image _).image _
  -- the deviating configurations with target `y`
  let D : Y → Set (Config X Val) := fun y ↦ {d | d ∈ M.devSet ℓ ∧ M.target ℓ d = y}
  -- the free images of class `y` in the last hidden layer
  let G : Y → Set (N.Hid N.L) := fun y ↦ N.fwd ℓ '' N.strictSet ℓ y \ N.fwd ℓ '' (p '' A.reach)
  have hemb : ∀ y, Nonempty (D y ↪ G y) := by
    intro y
    rw [← Cardinal.le_def]
    have h1 : #(D y) ≤ ℵ₀ :=
      Cardinal.mk_le_aleph0_iff.2 (hdev.mono (s₁ := D y) fun _ hd ↦ hd.1).to_subtype
    have h2 : ℵ₀ < #(G y) := by
      rw [← not_le, Cardinal.mk_le_aleph0_iff, Set.countable_coe_iff]
      intro hc
      refine hS y ((hc.union hbad).mono fun z hz ↦ ?_)
      by_cases hb : z ∈ N.fwd ℓ '' (p '' A.reach)
      · exact Or.inr hb
      · exact Or.inl ⟨hz, hb⟩
    exact h1.trans h2.le
  let e := fun y ↦ (hemb y).some
  -- pick an activation of class `y` behind each free image
  have hback : ∀ y (z : G y), ∃ h ∈ N.strictSet ℓ y, N.fwd ℓ h = z := fun y z ↦ z.prop.1
  choose g hgS hgeq using hback
  -- the embeddings of two classes never collide, and each is injective
  have key : ∀ y₁ y₂, y₁ = y₂ → ∀ d₁ d₂ (h₁ : d₁ ∈ D y₁) (h₂ : d₂ ∈ D y₂),
      (e y₁ ⟨d₁, h₁⟩ : N.Hid N.L) = e y₂ ⟨d₂, h₂⟩ → d₁ = d₂ := by
    rintro y₁ y₂ rfl d₁ d₂ h₁ h₂ h
    exact congrArg Subtype.val ((e y₁).injective (Subtype.ext h))
  refine ⟨fun d ↦ if hd : d ∈ M.devSet ℓ then g _ (e (M.target ℓ d) ⟨d, hd, rfl⟩) else 0,
    fun d hd ↦ ?_, fun d hd d' hd' h ↦ ?_⟩
  · simp only [hd, dite_true, hgeq]
    exact ⟨hgS _ _, (e (M.target ℓ d) ⟨d, hd, rfl⟩).prop.2⟩
  · simp only [Function.comp_apply, hd, hd', dite_true, hgeq] at h
    -- both images lie in the class of their target at the last hidden layer
    have hm : ∀ d (hd : d ∈ M.devSet ℓ),
        (e (M.target ℓ d) ⟨d, hd, rfl⟩ : N.Hid N.L) ∈ N.strictSet N.L (M.target ℓ d) :=
      fun d hd ↦ hgeq _ _ ▸ (Network.fwd_mem_strictSet hL).2 (hgS _ _)
    have hy := Network.eq_of_mem_strictSet (hm d hd) (by rw [h]; exact hm d' hd')
    exact key _ _ hy d d' _ _ h

/-- The fresh activations of the construction meet their specification. -/
theorem fresh_spec [Countable X] {ℓ : ℕ} (hL : ℓ ≤ N.L)
    (hS : Subsingleton X ∨ ∀ y, ¬ (N.fwd ℓ '' N.strictSet ℓ y).Countable)
    (p : Config X Val → N.Hid ℓ) : M.FreshSpec ℓ p (M.fresh ℓ p) :=
  Classical.epsilon_spec (M.exists_freshSpec hL hS p)

/-! ## Activations separate configurations -/

/-- At a layer with fresh activations, two reachable configurations whose post-intervention
activations reach the same point of the last hidden layer agree up to that layer, once the same
holds below it for the pre-intervention activations. -/
theorem cPost_inj_of_cPre_inj [Countable X] {ℓ : ℕ}
    (hF : M.FreshSpec ℓ (M.cPre ℓ) (M.fresh ℓ (M.cPre ℓ)))
    (hpre : ∀ c ∈ A.reach, ∀ c' ∈ A.reach,
      N.fwd ℓ (M.cPre ℓ c) = N.fwd ℓ (M.cPre ℓ c') → M.AgreeUpTo (ℓ - 1) c c')
    {c c' : Config X Val} (hc : c ∈ A.reach) (hc' : c' ∈ A.reach)
    (h : N.fwd ℓ (M.cPost ℓ c) = N.fwd ℓ (M.cPost ℓ c')) : M.AgreeUpTo ℓ c c' := by
  have hmem : ∀ c, c ∈ A.reach → M.Deviates ℓ c → M.normalize ℓ c ∈ M.devSet ℓ :=
    fun c hc hd ↦ ⟨c, ⟨hc, hd⟩, rfl⟩
  by_cases hd : M.Deviates ℓ c <;> by_cases hd' : M.Deviates ℓ c'
  · rw [M.cPost_of_deviates hd, M.cPost_of_deviates hd'] at h
    exact M.normalize_eq_iff.1 (hF.2 (hmem c hc hd) (hmem c' hc' hd') h)
  · rw [M.cPost_of_deviates hd, M.cPost_of_not_deviates hd'] at h
    exact absurd ⟨_, ⟨c', hc', rfl⟩, h.symm⟩ (hF.1 _ (hmem c hc hd)).2
  · rw [M.cPost_of_not_deviates hd, M.cPost_of_deviates hd'] at h
    exact absurd ⟨_, ⟨c, hc, rfl⟩, h⟩ (hF.1 _ (hmem c' hc' hd')).2
  · rw [M.cPost_of_not_deviates hd, M.cPost_of_not_deviates hd'] at h
    have hlow := hpre c hc c' hc' h
    refine ⟨hlow.1, fun η hη ↦ ?_⟩
    rcases Nat.lt_or_ge (M.layer η) ℓ with hlt | hge
    · exact hlow.2 η (by omega)
    · have hl : M.layer η = ℓ := le_antisymm hη hge
      have e1 : c.2 η = A.mech η c.1 (fun η' _ ↦ c.2 η') := by
        by_contra hne; exact hd ⟨η, hl, hne⟩
      have e2 : c'.2 η = A.mech η c'.1 (fun η' _ ↦ c'.2 η') := by
        by_contra hne; exact hd' ⟨η, hl, hne⟩
      rw [e1, e2, M.mech_congr (hlow.mono (by omega))]

/-- **Activations separate configurations** (condition ③ of Appendix F). For every hidden layer
`ℓ`, two reachable configurations whose pre-intervention activations reach the same point of the
last hidden layer agree below `ℓ`. With post-intervention activations they agree up to `ℓ`. The
base case is Assumption 2 at the last hidden layer. -/
theorem cPre_cPost_inj [Countable X] (hInj : InputInjective N) (hS : Subsingleton X ∨ FreshRoom N)
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hL : ℓ ≤ N.L) :
    (∀ c ∈ A.reach, ∀ c' ∈ A.reach,
      N.fwd ℓ (M.cPre ℓ c) = N.fwd ℓ (M.cPre ℓ c') → M.AgreeUpTo (ℓ - 1) c c') ∧
    (∀ c ∈ A.reach, ∀ c' ∈ A.reach,
      N.fwd ℓ (M.cPost ℓ c) = N.fwd ℓ (M.cPost ℓ c') → M.AgreeUpTo ℓ c c') := by
  have hF : ∀ ℓ, ℓ ≤ N.L → 1 ≤ ℓ → M.FreshSpec ℓ (M.cPre ℓ) (M.fresh ℓ (M.cPre ℓ)) :=
    fun ℓ hL h1 ↦ M.fresh_spec hL (hS.imp id fun h ↦ h ℓ h1 hL) _
  induction ℓ, h1 using Nat.le_induction with
  | base =>
    have hpre : ∀ c ∈ A.reach, ∀ c' ∈ A.reach,
        N.fwd 1 (M.cPre 1 c) = N.fwd 1 (M.cPre 1 c') → M.AgreeUpTo (1 - 1) c c' := by
      intro c _ c' _ h
      rw [cPre_one, cPre_one, ← Network.hidden, ← Network.hidden, N.fwd_hidden _ le_rfl hL,
        N.fwd_hidden _ le_rfl hL] at h
      refine ⟨hInj N.L N.one_le_L le_rfl h, fun η hη ↦ ?_⟩
      have := M.one_le_layer η
      omega
    exact ⟨hpre, fun c hc c' hc' ↦ M.cPost_inj_of_cPre_inj (hF 1 hL le_rfl) hpre hc hc'⟩
  | succ ℓ h1 ih =>
    have hpre : ∀ c ∈ A.reach, ∀ c' ∈ A.reach, N.fwd (ℓ + 1) (M.cPre (ℓ + 1) c) =
        N.fwd (ℓ + 1) (M.cPre (ℓ + 1) c') → M.AgreeUpTo (ℓ + 1 - 1) c c' := by
      intro c hc c' hc' h
      rw [M.cPre_succ h1, M.cPre_succ h1, ← N.fwd_step (by omega), ← N.fwd_step (by omega)] at h
      simpa using (ih (by omega)).2 c hc c' hc' h
    exact ⟨hpre, fun c hc c' hc' ↦
      M.cPost_inj_of_cPre_inj (hF (ℓ + 1) hL (by omega)) hpre hc hc'⟩

/-! ## The alignment map -/

variable (hV : ValueBound Val)

/-- **The alignment map exists** (Equations 29 and 34 of the paper). For every hidden layer `ℓ`,
`phiC ℓ` is a bijection that sends the post-intervention activation of every reachable
configuration to its target latent vector. -/
theorem phiC_spec [Countable X] (hInj : InputInjective N) (hS : Subsingleton X ∨ FreshRoom N)
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hL : ℓ ≤ N.L) :
    ∀ c ∈ A.reach, M.phiC hV ℓ (M.cPost ℓ c) = M.enc hV ℓ c := by
  have := M.finite_node
  set s : Set (N.Hid ℓ) := M.cPost ℓ '' A.reach with hs_def
  -- the map `cPost ℓ c ↦ enc ℓ c` on the countable set `s`
  let pick : s → Config X Val := fun z ↦ Classical.choose z.prop
  have hpick : ∀ z : s, pick z ∈ A.reach ∧ M.cPost ℓ (pick z) = z :=
    fun z ↦ Classical.choose_spec z.prop
  let f : s ↪ N.Hid ℓ := ⟨fun z ↦ M.enc hV ℓ (pick z), fun z z' h ↦ by
    have hagree := (M.enc_eq_iff hV h1 hL).1 h
    apply Subtype.ext
    rw [← (hpick z).2, ← (hpick z').2]
    exact (M.cPre_cPost_congr h1).2 _ _ hagree⟩
  -- `s` is countable and layer `ℓ` has continuum many activations
  have hcard : #s < #(N.Hid ℓ) := by
    obtain ⟨i, -⟩ := M.unused ℓ h1 hL
    have hs : #s ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.2 (A.reach_countable.image _).to_subtype
    have hreal : #ℝ ≤ #(N.Hid ℓ) :=
      Cardinal.mk_le_of_injective (f := fun r : ℝ ↦ fun _ : Fin (N.width ℓ) ↦ r)
        fun r r' h ↦ congrFun h i
    rw [mk_real] at hreal
    exact hs.trans_lt (aleph0_lt_continuum.trans_le hreal)
  obtain ⟨g, hg⟩ := Cardinal.extend_function_of_lt f hcard ⟨Equiv.refl _⟩
  apply Classical.epsilon_spec (p := fun g : N.Hid ℓ ≃ N.Hid ℓ ↦
    ∀ c ∈ A.reach, g (M.cPost ℓ c) = M.enc hV ℓ c)
  refine ⟨g, fun c hc ↦ ?_⟩
  have hz := hg ⟨M.cPost ℓ c, c, hc, rfl⟩
  simp only at hz
  rw [hz]
  apply (M.enc_eq_iff hV h1 hL).2
  set z : s := ⟨M.cPost ℓ c, c, hc, rfl⟩
  exact (M.cPre_cPost_inj hInj hS h1 hL).2 _ (hpick z).1 _ hc
    (congrArg (N.fwd ℓ) (hpick z).2)

/-! ## Activations predict the right class -/

omit [∀ η, Nonempty (Val η)] in
/-- Fixing no node gives the plain output: the target class at layer `0` is `f_A(x)`. -/
theorem target_zero (c : Config X Val) : M.target 0 c = A.compute c.1 := by
  have hfix : M.fixUpTo (Y := Y) 0 c.2 = AlgIntervention.none := by
    funext o
    cases o with
    | none => rfl
    | some η =>
      have := M.one_le_layer η
      simp only [fixUpTo, AlgIntervention.none]
      rw [ite_eq_right_iff.2 fun h ↦ absurd h (by omega)]
  rw [target, hfix]
  rfl

omit [∀ η, Nonempty (Val η)] in
/-- If a configuration does not deviate at layer `ℓ`, also fixing the nodes of layer `ℓ` does not
change the target class: they already hold the values their mechanisms give. -/
theorem target_of_not_deviates {ℓ : ℕ} {c : Config X Val} (h : ¬ M.Deviates ℓ c) :
    M.target ℓ c = M.target (ℓ - 1) c := by
  set I := M.fixUpTo (Y := Y) (ℓ - 1) c.2
  set J := M.fixUpTo (Y := Y) ℓ c.2
  -- below layer `ℓ`, the run under `I` holds the values of `c`
  have hbelow : ∀ η, M.layer η ≤ ℓ - 1 → A.runNodes c.1 I η = c.2 η := fun η hη ↦
    A.runNodes_of_some (by simp [I, fixUpTo, hη])
  have hnodes : A.runNodes c.1 J = A.runNodes c.1 I := by
    refine A.runNodes_of_fix_self fun η ↦ ?_
    by_cases hη : M.layer η ≤ ℓ - 1
    · left; simp [I, J, fixUpTo, hη, show M.layer η ≤ ℓ by omega]
    by_cases hη' : M.layer η ≤ ℓ
    · right
      have hl : M.layer η = ℓ := by have := M.one_le_layer η; omega
      have hnone : I (some η) = none := by simp [I, fixUpTo, hη]
      have hmech : (fun η' (_ : A.prec η' η) ↦ A.runNodes c.1 I η') = fun η' _ ↦ c.2 η' := by
        funext η' hη''
        exact hbelow η' (by have := M.respects η' η hη''; simp only [layer] at *; omega)
      have hval : c.2 η = A.mech η c.1 (fun η' _ ↦ c.2 η') := by
        by_contra hne; exact h ⟨η, hl, hne⟩
      simp only [J, fixUpTo, hη', ite_true]
      rw [A.runNodes_of_none hnone, hmech, ← hval]
    · left; simp [I, J, fixUpTo, hη, hη']
  simp only [target, Algorithm.output, Algorithm.state_none]
  rw [hnodes]
  rfl

/-- **Activations predict the right class** (condition ② of Appendix F). For every hidden layer
`ℓ` and reachable configuration `c`, running the rest of the network from `cPost ℓ c` gives
`argmax` equal to the algorithm's output when the nodes up to layer `ℓ` keep `c`'s values. -/
theorem argmax_rest_cPost [Countable X] {argmax : (Y → ℝ) → Y} {T : X → Y}
    (hArg : IsArgmax argmax) (hS : Subsingleton X ∨ FreshRoom N)
    (hT : SolvesTask N argmax T) (hA : A.Computes T) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hL : ℓ ≤ N.L) :
    ∀ c ∈ A.reach, argmax (N.rest ℓ (M.cPost ℓ c)) = M.target ℓ c := by
  -- a deviating configuration uses a fresh activation, chosen in the right class
  have hdev : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ N.L → ∀ c ∈ A.reach, M.Deviates ℓ c →
      argmax (N.rest ℓ (M.cPost ℓ c)) = M.target ℓ c := by
    intro ℓ h1 hL c hc hd
    rw [M.cPost_of_deviates hd]
    have hmem := ((M.fresh_spec hL (hS.imp id fun h ↦ h ℓ h1 hL) (M.cPre ℓ)).1 _
      ⟨c, ⟨hc, hd⟩, rfl⟩).1
    rw [hArg _ _ hmem, M.target_congr (M.agreeUpTo_normalize ℓ c)]
  induction ℓ, h1 using Nat.le_induction with
  | base =>
    intro c hc
    by_cases hd : M.Deviates 1 c
    · exact hdev 1 le_rfl hL c hc hd
    · rw [M.cPost_of_not_deviates hd, M.cPre_one, M.target_of_not_deviates hd, M.target_zero]
      exact (hT c.1).trans (hA c.1).symm
  | succ ℓ h1 ih =>
    intro c hc
    by_cases hd : M.Deviates (ℓ + 1) c
    · exact hdev (ℓ + 1) (by omega) hL c hc hd
    · rw [M.cPost_of_not_deviates hd, M.cPre_succ h1, ← N.rest_step (by omega),
        M.target_of_not_deviates hd]
      exact ih (by omega) c hc

end MatchableOrdering

end NonLinearRepresentation
