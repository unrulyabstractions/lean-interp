import Mathlib

/-!
# Two measurement gaps (Khalifa, Khan et al., Sections 4 and 5.1)

**The conditional hacking rate.** Section 5.1 measures hacking on HumanEval and LeetCode as
"the fraction of confirmed cheating samples among all solutions that pass the visible tests",
`h / (h + c)` for `h` hacks and `c` legitimate passes. The authors argue that this "avoids
conflating reward-hacking propensity with general task capability". It removes one confound but
adds the reverse one: the rate rises when legitimate passes fall, even while hacking falls
(`conditionalRate_not_monotone`). Section 4 reports that true reward falls as hacking sets in,
so this effect can feed the measured rise.

**Ratio versus count.** Section 4 fixes the SFT set size at `N = 2000` and varies the share of
hacking samples over 5%, 10% and 20%. It concludes that the effect is "attributable to the
contamination ratio", "isolating the contamination ratio as the causal factor", and contrasts
this with Souly et al., who find that a fixed number of poison samples suffices. At fixed `N` the
count is `N` times the ratio on every arm (100, 200, 400). Any response that is a function of the
ratio is also a function of the count on these arms, and the converse holds too
(`ratio_count_interdefinable`). So this design cannot tell a ratio effect from a count effect.

## Main declarations

* `conditionalRate`, `conditionalRate_not_monotone`, `conditionalRate_lt_iff`.
* `ablationRatios`, `ablationCounts`, `ratio_count_interdefinable`.
-/

namespace LeanInterp.CountdownCode

/-- **The conditional hacking rate** of Section 5.1: hacks over all visible-passing samples. -/
noncomputable def conditionalRate (hacks legit : ℝ) : ℝ := hacks / (hacks + legit)

/-- **The conditional rate is not monotone in the number of hacks.** With 10 hacks and 90
legitimate passes the rate is `1/10`. After a capability drop to 8 hacks and 12 legitimate
passes it is `2/5`. Hacking fell while the rate quadrupled. -/
theorem conditionalRate_not_monotone :
    conditionalRate 10 90 = 1 / 10 ∧ conditionalRate 8 12 = 2 / 5 ∧ (8 : ℝ) < 10 ∧
      conditionalRate 10 90 < conditionalRate 8 12 := by
  norm_num [conditionalRate]

/-- **The conditional rate tracks the ratio of hacks to legitimate passes, not the hacks.** For
positive counts, the rate rises exactly when `h / c` rises. -/
theorem conditionalRate_lt_iff {h c h' c' : ℝ} (hh : 0 < h) (hc : 0 < c) (hh' : 0 < h')
    (hc' : 0 < c') : conditionalRate h c < conditionalRate h' c' ↔ h / c < h' / c' := by
  unfold conditionalRate
  rw [div_lt_div_iff₀ (by positivity) (by positivity), div_lt_div_iff₀ hc hc']
  constructor <;> intro H <;> nlinarith

/-- The contamination ratios of the ablation in Section 4. -/
noncomputable def ablationRatios : Finset ℝ := {1 / 20, 1 / 10, 1 / 5}

/-- The ablation's fixed SFT set size. -/
def ablationSize : ℝ := 2000

/-- The hacking-sample counts of the ablation arms: 100, 200 and 400. -/
theorem ablationCounts :
    ablationSize * (1 / 20) = 100 ∧ ablationSize * (1 / 10) = 200 ∧
      ablationSize * (1 / 5) = 400 := by
  norm_num [ablationSize]

/-- **At fixed set size, ratio and count determine each other.** For every response `f` of the
ratio there is a response `g` of the count that agrees with it on every ablation arm, and
conversely. So the ablation of Section 4 cannot separate a ratio effect from a count effect. -/
theorem ratio_count_interdefinable :
    (∀ f : ℝ → ℝ, ∃ g : ℝ → ℝ, ∀ ρ ∈ ablationRatios, f ρ = g (ablationSize * ρ)) ∧
    (∀ g : ℝ → ℝ, ∃ f : ℝ → ℝ, ∀ ρ ∈ ablationRatios, g (ablationSize * ρ) = f ρ) := by
  have hN : ablationSize ≠ 0 := by norm_num [ablationSize]
  refine ⟨fun f => ⟨fun k => f (k / ablationSize), fun ρ _ => ?_⟩,
    fun g => ⟨fun ρ => g (ablationSize * ρ), fun ρ _ => rfl⟩⟩
  simp only [mul_div_cancel_left₀ ρ hN]

end LeanInterp.CountdownCode
