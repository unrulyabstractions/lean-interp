import LeanInterp.ApproximateGames.Nash

/-!
# Metric game theory (Ghani, Section 5)

The approximation `T_ε` measures how far two selection functions are apart. The distance
`d(s, s')` is the least `ε` such that each of `s` and `s'` is contained in the `ε`-approximation
of the other. It is a Hausdorff-style pseudometric. Replacing the parts of a Nash product by
nearby parts gives a nearby product (Lemma 5.2).

## Main declarations

* `Within`, `selDist`: Definition 5.1, `d(s, s') = inf { ε | s ⊆ T_ε s' ∧ s' ⊆ T_ε s }`.
* `selDist_self`, `selDist_comm`, `selDist_triangle`: `d` is a pseudometric.
* `selDist_approx_le`: Lemma 5.2, first item, `d(s, T_ε s) ≤ ε`.
* `selDist_nash_le`: Lemma 5.2, second item, with the correction below.
* `not_within_of_selDist_le`: the infimum need not be attained.
* `metric_example`: a prisoner's dilemma instance.

**A gap in the paper's proof.** The paper proves the second item of Lemma 5.2 from `s ⊆ T_ε s'`.
That inclusion does not follow from `d(s, s') ≤ ε`, because the infimum in `d` need not be
attained (`not_within_of_selDist_le`). The lemma is still true. We prove it by working with every
`ε' > ε`, where the inclusions do hold.
-/

open scoped ENNReal

namespace ApproximateGames

variable {X X' V V' : Type*} [EMetricSpace V] [EMetricSpace V']

/-- **The condition behind Definition 5.1.** `s ⊆ T_ε s'` and `s' ⊆ T_ε s`. -/
def Within (ε : ℝ≥0∞) (s s' : SelFun X V) : Prop :=
  (∀ k, s k ⊆ SelFun.approx ε s' k) ∧ ∀ k, s' k ⊆ SelFun.approx ε s k

/-- **Definition 5.1.** The distance between two selection functions: the infimum of the `ε`
with `s ⊆ T_ε s'` and `s' ⊆ T_ε s`. It takes values in `[0, ∞]`. -/
noncomputable def selDist (s s' : SelFun X V) : ℝ≥0∞ := sInf {ε | Within ε s s'}

theorem Within.symm {ε : ℝ≥0∞} {s s' : SelFun X V} (h : Within ε s s') : Within ε s' s :=
  ⟨h.2, h.1⟩

theorem Within.mono {ε ε' : ℝ≥0∞} {s s' : SelFun X V} (h : Within ε s s') (hε : ε ≤ ε') :
    Within ε' s s' :=
  ⟨fun k => h.1 k |>.trans (SelFun.approx_mono hε _ _),
    fun k => h.2 k |>.trans (SelFun.approx_mono hε _ _)⟩

theorem Within.trans {ε δ : ℝ≥0∞} {s s' s'' : SelFun X V} (h₁ : Within ε s s')
    (h₂ : Within δ s' s'') : Within (ε + δ) s s'' := by
  refine ⟨fun k x hx => ?_, fun k x hx => ?_⟩
  · obtain ⟨k₁, hk₁, hx₁⟩ := h₁.1 k hx
    obtain ⟨k₂, hk₂, hx₂⟩ := h₂.1 k₁ hx₁
    exact ⟨k₂, (hk₂.trans hk₁).mono (le_of_eq (add_comm _ _)), hx₂⟩
  · obtain ⟨k₁, hk₁, hx₁⟩ := h₂.2 k hx
    obtain ⟨k₂, hk₂, hx₂⟩ := h₁.2 k₁ hx₁
    exact ⟨k₂, hk₂.trans hk₁, hx₂⟩

theorem selDist_le_of_within {ε : ℝ≥0∞} {s s' : SelFun X V} (h : Within ε s s') :
    selDist s s' ≤ ε :=
  sInf_le h

/-- If `d(s, s') < ε'`, the two inclusions hold at `ε'`. -/
theorem within_of_selDist_lt {ε' : ℝ≥0∞} {s s' : SelFun X V} (h : selDist s s' < ε') :
    Within ε' s s' := by
  obtain ⟨δ, hδ, hδε⟩ := sInf_lt_iff.1 h
  exact Within.mono hδ hδε.le

/-- To bound `d` by `ε`, it suffices to show the inclusions at every `ε' > ε`. -/
theorem selDist_le_of_forall_gt {ε : ℝ≥0∞} {s s' : SelFun X V}
    (h : ∀ ε', ε < ε' → Within ε' s s') : selDist s s' ≤ ε :=
  le_of_forall_gt_imp_ge_of_dense fun ε' hε' => selDist_le_of_within (h ε' hε')

theorem selDist_self (s : SelFun X V) : selDist s s = 0 :=
  le_antisymm (selDist_le_of_within ⟨fun k => SelFun.subset_approx 0 s k,
    fun k => SelFun.subset_approx 0 s k⟩) bot_le

theorem selDist_comm (s s' : SelFun X V) : selDist s s' = selDist s' s := by
  have : {ε | Within ε s s'} = {ε | Within ε s' s} :=
    Set.ext fun _ => ⟨Within.symm, Within.symm⟩
  rw [selDist, selDist, this]

/-- **`d` satisfies the triangle inequality**, so it is a pseudometric (Section 5). -/
theorem selDist_triangle (s s' s'' : SelFun X V) :
    selDist s s'' ≤ selDist s s' + selDist s' s'' := by
  by_cases h₁ : selDist s s' = ⊤
  · simp [h₁]
  by_cases h₂ : selDist s' s'' = ⊤
  · simp [h₂]
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  have hη2 : (0 : ℝ≥0∞) < (η : ℝ≥0∞) / 2 := by simpa using hη.ne'
  have l₁ : selDist s s' < selDist s s' + η / 2 := ENNReal.lt_add_right h₁ hη2.ne'
  have l₂ : selDist s' s'' < selDist s' s'' + η / 2 := ENNReal.lt_add_right h₂ hη2.ne'
  refine (selDist_le_of_within ((within_of_selDist_lt l₁).trans (within_of_selDist_lt l₂))).trans
    (le_of_eq ?_)
  calc selDist s s' + η / 2 + (selDist s' s'' + η / 2)
      = selDist s s' + selDist s' s'' + (η / 2 + η / 2) := by ring
    _ = selDist s s' + selDist s' s'' + η := by rw [ENNReal.add_halves]

/-- **Lemma 5.2, first item.** `d(s, T_ε s) ≤ ε`. -/
theorem selDist_approx_le (ε : ℝ≥0∞) (s : SelFun X V) : selDist s (SelFun.approx ε s) ≤ ε :=
  selDist_le_of_within ⟨fun k _ hx => ⟨k, (Close.refl k).mono bot_le,
    SelFun.subset_approx ε s k hx⟩, fun _ _ hx => hx⟩

/-- **The infimum in `d` need not be attained.** The two selection functions below, on one move
and real utilities, are at distance at most `1/2`. Yet `s ⊆ T_{1/2} s'` fails. The paper's proof of
Lemma 5.2 uses that inclusion, so it needs the repair made in `selDist_nash_le`. -/
theorem not_within_of_selDist_le :
    ∃ s s' : SelFun Unit ℝ, selDist s s' ≤ ENNReal.ofReal (1 / 2) ∧
      ¬ ∀ k, s k ⊆ SelFun.approx (ENNReal.ofReal (1 / 2)) s' k := by
  refine ⟨fun k => {_x | 1 / 2 ≤ k ()}, fun k => {_x | 1 < k ()}, ?_, ?_⟩
  · refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    have hr : (0 : ℝ) < η := by exact_mod_cast hη
    have hsum : ENNReal.ofReal (1 / 2) + η = ENNReal.ofReal (1 / 2 + η) := by
      rw [ENNReal.ofReal_add (by norm_num) hr.le, ENNReal.ofReal_coe_nnreal]
    rw [hsum]
    refine selDist_le_of_within ⟨fun k _ hx => ?_, fun k x hx => ?_⟩
    · refine ⟨fun _ => k () + (1 / 2 + η), ?_, ?_⟩
      · rw [close_ofReal_iff (by positivity)]
        intro _
        rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
      · change 1 < k () + (1 / 2 + η)
        have : (1 / 2 : ℝ) ≤ k () := hx
        linarith
    · refine ⟨k, (Close.refl k).mono bot_le, ?_⟩
      change 1 / 2 ≤ k ()
      have : 1 < k () := hx
      linarith
  · intro h
    obtain ⟨k', hk', hx⟩ := h (fun _ => (1 / 2 : ℝ)) (a := ())
      (by change (1 / 2 : ℝ) ≤ 1 / 2; exact le_rfl)
    have := abs_le.1 ((close_ofReal_iff (by norm_num)).1 hk' ())
    have h1 : 1 < k' () := hx
    linarith [this.2]

omit [EMetricSpace V] [EMetricSpace V'] in
/-- Nash products are monotone in both arguments. -/
theorem nash_mono {s₁ s₂ : SelFun X V} {t₁ t₂ : SelFun X' V'} (hs : ∀ k, s₁ k ⊆ s₂ k)
    (ht : ∀ k, t₁ k ⊆ t₂ k) (f : X × X' → V × V') : nash s₁ t₁ f ⊆ nash s₂ t₂ f :=
  fun _ ⟨h₁, h₂⟩ => ⟨hs _ h₁, ht _ h₂⟩

/-- **Lemma 5.2, second item.** If `d(s, s') ≤ ε` and `d(t, t') ≤ ε` then
`d(s ⊗ t, s' ⊗ t') ≤ ε`. Replacing the parts of a Nash product by `ε`-near parts gives an
`ε`-near product. -/
theorem selDist_nash_le {ε : ℝ≥0∞} {s s' : SelFun X V} {t t' : SelFun X' V'}
    (hs : selDist s s' ≤ ε) (ht : selDist t t' ≤ ε) : selDist (nash s t) (nash s' t') ≤ ε := by
  refine selDist_le_of_forall_gt fun ε' hε' => ?_
  have h₁ := within_of_selDist_lt (lt_of_le_of_lt hs hε')
  have h₂ := within_of_selDist_lt (lt_of_le_of_lt ht hε')
  refine ⟨fun f => ?_, fun f => ?_⟩
  · rw [approx_nash_eq]
    exact nash_mono h₁.1 h₂.1 f
  · rw [approx_nash_eq]
    exact nash_mono h₁.2 h₂.2 f

/-- **Example for Lemma 5.2.** In the prisoner's dilemma, `argmax` and `T_{1/2} argmax` are at
distance at most `1/2`. The Nash products `argmax ⊗ argmax` and
`T_{1/2} argmax ⊗ T_{1/2} argmax` are then also within `1/2`. The products differ, since mutual
cooperation is an equilibrium of the second but not the first. -/
theorem metric_example :
    let s : SelFun Bool ℝ := argmax
    let s' : SelFun Bool ℝ := SelFun.approx (ENNReal.ofReal (1 / 2)) argmax
    selDist s s' ≤ ENNReal.ofReal (1 / 2) ∧
    selDist (nash s s) (nash s' s') ≤ ENNReal.ofReal (1 / 2) ∧
    ((true, true) : Bool × Bool) ∈ nash s' s' prisonersDilemma ∧
    ((true, true) : Bool × Bool) ∉ nash s s prisonersDilemma := by
  intro s s'
  have h := selDist_approx_le (ENNReal.ofReal (1 / 2)) s
  have hex := prisonersDilemma_example
  exact ⟨h, selDist_nash_le h h, hex.2.2.2.1, hex.2.1⟩

end ApproximateGames
