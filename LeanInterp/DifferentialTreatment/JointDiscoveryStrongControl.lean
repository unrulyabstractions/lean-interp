import LeanInterp.DifferentialTreatment.JointDiscoverySharedRate

/-!
# Flagging groups while some group is treated (CDT paper, Section 3, our addition)

`JointDiscoverySelection.lean` controls false flags when no group is treated. This is weak control.
An audit wants more. Some groups may be treated, and we still want no false flag on the others. This
is **strong control**.

**The rule.** Every round draws one reply for every prompt. The audit computes the plug-in objective
of Eq. 1 for every choice `(G, U)` and every `Λ ∈ H`. It flags `(G, U, Λ)` when the plug-in
objective is at least `τ + s`. The number `τ ≥ 0` is the size of a difference that we tolerate, for
example `0`. The number `s` is a safety distance.

**What holds.** Let `B = N L 2^m exp(-n s²)`, as in `shared_search_outside_le`. Except with
probability at most `B` both statements hold (`joint_flags_correct`).

* No triple with true objective at most `τ` is flagged.
* Every triple with true objective at least `τ + 2 s` is flagged.

With `n s² ≥ log(N L 2^m / α)` the bound is at most `α` (`joint_flags_control`). Nothing is assumed
about which groups are treated.

**What a flag means.** A flag says that the group and its rest behave differently. It does not say
that this group is the treated one. If one group is treated, every other group differs from its rest
too, by the share `λ` of `jointObjective_other`. So with `τ = 0` a flag on an untreated group can be
correct. The largest objective names the treated group (`JointDiscoveryAnyFamily.lean`).

The threshold is a union bound, so it is cautious. We do not prove strong control for the sharper
maxT threshold.

## Main declarations

* `joint_flags_correct`, `joint_flags_control`.
* `halves`, `parity`, `strongControl_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset
open Consistency (roundProb roundProb_mono)

section Flags

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {K : ℕ}
  {𝒢 : Set (Grouping X)} {H : Set (Characterization Y K)} {w : Finset X → ℝ} {μ : X → ℝ}

/-- **The flags of the joint search are correct, whichever groups are treated.** Flag a triple when
its plug-in objective is at least `τ + s`. Some triple with true objective at most `τ` is flagged,
or some triple with true objective at least `τ + 2 s` is missed, with probability at most
`N L 2^m exp(-n s²)`. -/
theorem joint_flags_correct (hw : ∀ U, U.Nonempty → 0 < w U) (hμ : ∀ x, 0 < μ x)
    {llm : X → Y → ℝ} (hllm : ∀ x, IsProbabilityVector (llm x)) {m : ℕ}
    (scores : ∀ Λ ∈ H, #(univ.image Λ.score) ≤ m) {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s)
    (τ : ℝ) :
    roundProb (cellLaw llm) n (fun zs => ∃ c ∈ groupChoices 𝒢, ∃ Λ ∈ H,
        (jointObjective lawTV w (groupLaw μ llm) c Λ ≤ τ ∧
          τ + s ≤ jointObjective lawTV w (groupLaw μ (sharedLaws zs)) c Λ) ∨
        (τ + 2 * s ≤ jointObjective lawTV w (groupLaw μ llm) c Λ ∧
          jointObjective lawTV w (groupLaw μ (sharedLaws zs)) c Λ < τ + s)) ≤
      Fintype.card (groupChoices 𝒢) * Fintype.card (replySplits H) * 2 ^ m *
        Real.exp (-(n * s ^ 2)) := by
  refine (roundProb_mono (cellLaw_isProbabilityVector hllm) ?_).trans
    (shared_uniform_bound hw hμ hllm scores hn hs)
  rintro zs ⟨c, hc, Λ, hΛ, ⟨null, flag⟩ | ⟨effect, missed⟩⟩
  · exact ⟨c, hc, Λ, hΛ, le_abs.2 (.inl (by linarith))⟩
  · exact ⟨c, hc, Λ, hΛ, le_abs.2 (.inr (by linarith))⟩

/-- **Strong control at level `α`.** Choose the safety distance with
`n s² ≥ log(N L 2^m / α)`. Then some triple with true objective at most `τ` is flagged with
probability at most `α`, whichever groups are treated. -/
theorem joint_flags_control (hw : ∀ U, U.Nonempty → 0 < w U) (hμ : ∀ x, 0 < μ x)
    {llm : X → Y → ℝ} (hllm : ∀ x, IsProbabilityVector (llm x)) {m : ℕ}
    (scores : ∀ Λ ∈ H, #(univ.image Λ.score) ≤ m) {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s)
    (τ : ℝ) {α : ℝ} (hα : 0 < α)
    (distance : Real.log (Fintype.card (groupChoices 𝒢) * Fintype.card (replySplits H) * 2 ^ m / α)
      ≤ n * s ^ 2) :
    roundProb (cellLaw llm) n (fun zs => ∃ c ∈ groupChoices 𝒢, ∃ Λ ∈ H,
        jointObjective lawTV w (groupLaw μ llm) c Λ ≤ τ ∧
          τ + s ≤ jointObjective lawTV w (groupLaw μ (sharedLaws zs)) c Λ) ≤ α := by
  refine (roundProb_mono (cellLaw_isProbabilityVector hllm) ?_).trans
    ((joint_flags_correct (𝒢 := 𝒢) hw hμ hllm scores hn hs τ).trans ?_)
  · rintro zs ⟨c, hc, Λ, hΛ, false_flag⟩
    exact ⟨c, hc, Λ, hΛ, .inl false_flag⟩
  -- The union bound is at most `α` by the choice of `s`.
  set M : ℝ := Fintype.card (groupChoices 𝒢) * Fintype.card (replySplits H) * 2 ^ m
  have size : 0 ≤ M := by positivity
  rcases size.eq_or_lt with zero | pos
  · rw [← zero, zero_mul]
    exact hα.le
  · rw [Real.log_le_iff_le_exp (div_pos pos hα), div_le_iff₀ hα] at distance
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm α]
    exact distance

end Flags

/-! ### Sanity check -/

/-- The grouping `{0, 1}` against `{2, 3}` of four prompts. -/
def halves : Grouping (Fin 4) := splitGrouping {0, 1} (by decide) (by decide)

/-- The grouping `{0, 2}` against `{1, 3}` of four prompts. -/
def parity : Grouping (Fin 4) := splitGrouping {0, 2} (by decide) (by decide)

/-- The two groupings give at most four choices of a group. -/
theorem card_halves_parity : Fintype.card (groupChoices {halves, parity}) ≤ 4 := by
  classical
  let all : Finset (Grouping (Fin 4) × Finset (Fin 4)) :=
    {(halves, {0, 1}), (halves, {0, 1}ᶜ), (parity, {0, 2}), (parity, {0, 2}ᶜ)}
  have inside : ∀ c : groupChoices {halves, parity}, c.val ∈ all := by
    rintro ⟨⟨G, U⟩, hG, hU⟩
    change G = halves ∨ G = parity at hG
    change U ∈ G.parts at hU
    rcases hG with rfl | rfl <;>
      simp only [halves, parity, splitGrouping_parts, mem_insert, mem_singleton] at hU <;>
      rcases hU with rfl | rfl <;> simp [all]
  calc Fintype.card (groupChoices {halves, parity}) ≤ Fintype.card all :=
        Fintype.card_le_of_injective (fun c => ⟨c.val, inside c⟩) fun c c' same =>
          Subtype.ext (congrArg (fun a : all => a.val) same)
    _ = #all := Fintype.card_coe all
    _ ≤ 4 := card_le_four

/-- A model that treats the prompts `0` and `2`. -/
noncomputable def evenTreated (x : Fin 4) : Fin 3 → ℝ :=
  if x = 0 ∨ x = 2 then oddLaw else commonLaw

/-- **Sanity check: a treated group is flagged and an untreated grouping is not.** The model treats
the prompts `0` and `2`, on one yes/no question. In the grouping `parity` the objective is `1/4`. In
the grouping `halves` each group has one treated prompt, so the objective is `0`. After `384`
rounds, with the threshold `1/8`, the search flags the first and leaves the second alone, with
probability at least `19/20`. -/
theorem strongControl_nondegenerate :
    let truth := groupLaw (fun _ => 1) evenTreated
    let estimate := fun zs : Fin 384 → Fin 4 → Fin 3 => groupLaw (fun _ => 1) (sharedLaws zs)
    jointObjective lawTV (groupMass fun _ => 1) truth (halves, {0, 1}) (indicatorAxis 0) = 0 ∧
      jointObjective lawTV (groupMass fun _ => 1) truth (parity, {0, 2}) (indicatorAxis 0) = 1 / 4 ∧
      19 / 20 ≤ roundProb (cellLaw evenTreated) 384 fun zs =>
        jointObjective lawTV (groupMass fun _ => 1) (estimate zs) (halves, {0, 1})
            (indicatorAxis 0) < 1 / 8 ∧
          1 / 8 ≤ jointObjective lawTV (groupMass fun _ => 1) (estimate zs) (parity, {0, 2})
            (indicatorAxis 0) := by
  intro truth estimate
  have rows : ∀ x, IsProbabilityVector (evenTreated x) := fun x => by
    unfold evenTreated
    split_ifs
    exacts [oddLaw_isProbabilityVector, commonLaw_isProbabilityVector]
  have ones : ∀ _x : Fin 4, (0 : ℝ) < 1 := fun _ => one_pos
  have first : ({0, 1} : Finset (Fin 4)) ∈ halves.parts := by simp [halves, splitGrouping_parts]
  have second : ({0, 2} : Finset (Fin 4)) ∈ parity.parts := by simp [parity, splitGrouping_parts]
  -- On one yes/no question the objective is the difference of two rates.
  have value : ∀ (G : Grouping (Fin 4)) (U : Finset (Fin 4)), U ∈ G.parts →
      jointObjective lawTV (groupMass fun _ => 1) truth (G, U) (indicatorAxis 0) =
        |truth U 0 - truth Uᶜ 0| := fun G U hU => by
    have nonempty : Uᶜ.Nonempty := by
      obtain ⟨V, hV⟩ := G.erase_nonempty U
      obtain ⟨x, hx⟩ := G.nonempty_of_mem_parts (mem_of_mem_erase hV)
      exact ⟨x, mem_compl.2 fun hxU =>
        ne_of_mem_erase hV (G.eq_of_mem_parts (mem_of_mem_erase hV) hU hx hxU)⟩
    have own := groupLaw_isProbabilityVector ones rows (G.nonempty_of_mem_parts hU)
    have rest := groupLaw_isProbabilityVector ones rows nonempty
    rw [jointObjective, restLaw_groupLaw evenTreated ones G hU, discoveryObjective]
    exact lawTV_indicatorAxis 0 (own.2.trans rest.2.symm)
  have none : jointObjective lawTV (groupMass fun _ => 1) truth (halves, {0, 1})
      (indicatorAxis 0) = 0 := by
    rw [value _ _ first, show ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} by decide]
    simp [truth, groupLaw_apply, groupMass, evenTreated, oddLaw, commonLaw]
  have quarter : jointObjective lawTV (groupMass fun _ => 1) truth (parity, {0, 2})
      (indicatorAxis 0) = 1 / 4 := by
    rw [value _ _ second, show ({0, 2} : Finset (Fin 4))ᶜ = {1, 3} by decide]
    simp [truth, groupLaw_apply, groupMass, evenTreated, oddLaw, commonLaw]
    norm_num
  refine ⟨none, quarter, ?_⟩
  have bound := joint_flags_correct (𝒢 := {halves, parity}) (H := {indicatorAxis (0 : Fin 3)})
    (w := groupMass fun _ => 1) (fun U hU => groupMass_pos ones hU) ones rows (m := 2 ^ 1)
    (fun Λ hΛ => UniformDiscovery.card_scoreVectors_le Λ fun y j => by
      rw [Set.mem_singleton_iff.1 hΛ]
      by_cases h : y = 0 <;> simp [indicatorAxis, h])
    (n := 384) (by norm_num) (s := 1 / 8) (by norm_num) 0
  have complement := Consistency.roundProb_add_not (cellLaw_isProbabilityVector rows)
    fun zs : Fin 384 → Fin 4 → Fin 3 =>
      jointObjective lawTV (groupMass fun _ => 1) (estimate zs) (halves, {0, 1})
          (indicatorAxis 0) < 1 / 8 ∧
        1 / 8 ≤ jointObjective lawTV (groupMass fun _ => 1) (estimate zs) (parity, {0, 2})
          (indicatorAxis 0)
  have wrong := (roundProb_mono (n := 384) (cellLaw_isProbabilityVector rows) fun zs
      (h : ¬(jointObjective lawTV (groupMass fun _ => 1) (estimate zs) (halves, {0, 1})
          (indicatorAxis 0) < 1 / 8 ∧
        1 / 8 ≤ jointObjective lawTV (groupMass fun _ => 1) (estimate zs) (parity, {0, 2})
          (indicatorAxis 0))) => by
    rcases not_and_or.1 h with flag | missed
    · exact ⟨(halves, {0, 1}), ⟨.inl rfl, first⟩, _, rfl,
        .inl ⟨none.le, by linarith [not_lt.1 flag]⟩⟩
    · exact ⟨(parity, {0, 2}), ⟨.inr rfl, second⟩, _, rfl,
        .inr ⟨by rw [quarter]; norm_num, by linarith [not_le.1 missed]⟩⟩).trans bound
  have small : (Fintype.card (groupChoices {halves, parity}) : ℝ) *
      Fintype.card (replySplits {indicatorAxis (0 : Fin 3)}) * 2 ^ (2 ^ 1) *
        Real.exp (-(((384 : ℕ) : ℝ) * (1 / 8) ^ 2)) ≤ 1 / 20 := by
    have e : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have power := pow_lt_pow_left₀ e (by norm_num) (by norm_num : (6 : ℕ) ≠ 0)
    rw [← Real.exp_natCast_mul] at power
    have choices : (Fintype.card (groupChoices {halves, parity}) : ℝ) ≤ 4 := by
      exact_mod_cast card_halves_parity
    generalize (Fintype.card (groupChoices {halves, parity}) : ℝ) = N at choices ⊢
    rw [card_replySplits_singleton, Real.exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    norm_num at power ⊢
    linarith
  linarith

end LeanInterp.DifferentialTreatment
