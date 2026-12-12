import LeanInterp.DifferentialTreatmentTest.Exchangeability

/-!
# Judge noise and labeling noise: which keep the registered test valid (Section 4)

The registered test is valid when the judged rates are exchangeable across groups within each
instruction (`registered_valid_of_blind_judge`). This file asks which kinds of noise keep that
condition and which break it.

**Judge error as a channel.** On a reply whose true verdict is no, the judge says yes with
probability `e₀`; on a yes-reply it says no with probability `e₁`. Its yes-rate on a reply with
true verdict `t ∈ [0, 1]` is `(1 - e₁) t + e₀ (1 - t)` (`channelJudge`). The difference
`1 - e₀ - e₁` is its **informedness**.

* **Group-blind error keeps validity.** If the error rates do not depend on the group, the
  channel judge is blind (`channelJudge_isBlind`), and the test stays valid
  (`registered_valid_of_channelJudge`).
* **Random verdicts keep validity.** The judge's verdicts are random draws, not rates. Give every
  cell its own judge randomness, drawn independently from one law `ν` and independently of the
  replies. Then the replies with their noise stay exchangeable (`lawInvariant_withNoise`), and a
  judge that reads only the reply and the noise keeps the test valid
  (`registered_valid_of_noisy_blind_judge`).
* **Group-dependent error breaks validity.** Two groups, both models treat them alike, and the
  judge's informedness differs between the groups on some axis. Then the judged excess is a
  mirror excess and the exact p-value is `2 / 2^m` with probability one
  (`groupDependentJudge_exact_invalid`). The judge that sees the group of
  `judgeSeesGroup_exact_invalid` is the special case `e₀ = 0`, `e₁ = (0, 1)`
  (`seeingJudge_eq_channelJudge`). If the error rates differ by group but the informedness
  does not (so `e₀` and `e₁` move in opposite directions), the excess is zero and the p-value is
  one: the baseline cancels the error (`groupDependentJudge_cancels`). A false positive rate that
  differs alone changes the informedness, so it falls under the invalid case.
* **Error that depends on a cue in the reply is the same thing.** A blind judge that reads the
  group off a reply that names it has exactly the rates of a judge told the group
  (`judgeRates_readsCue_echo`).

**Labeling noise.** A prompt meant for group `c` may carry another group's cue. Under the null
of no treatment the reply does not depend on the cue, so the cue assignment does not matter: if
the reply randomness of the cells is exchangeable, the replies are exchangeable whatever cue each
prompt got (`lawInvariant_mislabeled_null`), and the test is valid
(`registered_valid_of_mislabeled_null`). Mislabeling costs power only; `NoiseRobustnessLabels`
computes how much.

## Main declarations

* `channelJudge`, `channelJudge_isBlind`, `registered_valid_of_channelJudge`.
* `Arr.instFintype`, `zipArr`, `FinDist.withNoise`, `lawInvariant_withNoise`,
  `registered_valid_of_noisy_blind_judge`.
* `excess_channelJudge_sameReplies`, `groupDependentJudge_exact_invalid`,
  `groupDependentJudge_cancels`, `seeingJudge_eq_channelJudge`.
* `echoCue`, `readsCue`, `judgeRates_readsCue_echo`.
* `mislabeledReplies`, `lawInvariant_mislabeled_null`, `registered_valid_of_mislabeled_null`.
* Sanity checks: `sanity_noisyJudge`, `sanity_mislabeled`.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset

variable {G I J Resp : Type*}

/-! ### Judge error as a channel -/

/-- The **channel judge**. `truth y j ∈ [0, 1]` is the true verdict of reply `y` on axis `j`. A
judge with false positive rate `e₀ c j` and false negative rate `e₁ c j` for group `c` says yes
at rate `(1 - e₁) t + e₀ (1 - t)`. -/
def channelJudge (e₀ e₁ : G → J → ℝ) (truth : Resp → J → ℝ) : G → Resp → J → ℝ :=
  fun c y j => (1 - e₁ c j) * truth y j + e₀ c j * (1 - truth y j)

/-- A channel judge whose error rates do not depend on the group is blind. -/
theorem channelJudge_isBlind (e₀ e₁ : J → ℝ) (truth : Resp → J → ℝ) :
    IsBlind (channelJudge (G := G) (fun _ => e₀) (fun _ => e₁) truth) := fun _ _ => rfl

/-- **A group-blind judge error keeps the registered test valid.** With exchangeable replies,
a channel judge whose error rates may differ by axis but not by group gives a valid exact and
Monte Carlo test. -/
theorem registered_valid_of_channelJudge [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
    [Fintype J] {Ω : Type*} [Fintype Ω] (P : FinDist Ω) (resp : Ω → ResponseGrid G I Resp)
    (hresp : LawInvariant (Relabel G I) P resp) (e₀ e₁ : J → ℝ) (truth : Resp → J → ℝ) (R : ℕ)
    {a : ℝ} (ha : 0 ≤ a) :
    P.probOf (fun ω => exactPValue (Relabel G I) statS
        (excess (judgeRates (channelJudge (fun _ => e₀) (fun _ => e₁) truth) (resp ω))) ≤ a) ≤
        a ∧
      P.expect (fun ω => mcRejectProb (Relabel G I) statS
        (excess (judgeRates (channelJudge (fun _ => e₀) (fun _ => e₁) truth) (resp ω))) R a) ≤
        a :=
  registered_valid_of_blind_judge P resp (channelJudge_isBlind e₀ e₁ truth) hresp R ha

/-! ### Random verdicts: independent judge noise in every cell -/

/-- Arrays over finitely many groups and instructions, with finitely many entries, form a finite
type. -/
instance Arr.instFintype {β : Type*} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
    [Fintype β] : Fintype (Arr G I β) :=
  inferInstanceAs (Fintype (G → I → β))

/-- Pair two arrays cell by cell. -/
def zipArr {β Ξ : Type*} (x : Arr G I β) (ξ : Arr G I Ξ) : Arr G I (β × Ξ) :=
  fun c i => (x c i, ξ c i)

/-- Pairing commutes with relabelling. -/
theorem zipArr_smul {β Ξ : Type*} (π : Relabel G I) (x : Arr G I β) (ξ : Arr G I Ξ) :
    π • zipArr x ξ = zipArr (π • x) (π • ξ) := rfl

section Noise

variable [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] {Ξ : Type*} [Fintype Ξ]

/-- The weight of a noise array: every cell draws its noise independently from `ν`. -/
def noiseWeight (ν : FinDist Ξ) (ξ : Arr G I Ξ) : ℝ := ∏ c, ∏ i, ν.prob (ξ c i)

omit [DecidableEq G] [DecidableEq I] in
/-- Relabelling a noise array does not change its weight: the cells are independent and alike. -/
theorem noiseWeight_smul (ν : FinDist Ξ) (π : Relabel G I) (ξ : Arr G I Ξ) :
    noiseWeight ν (π • ξ) = noiseWeight ν ξ := by
  unfold noiseWeight
  simp only [Arr.smul_apply]
  rw [prod_comm]
  conv_rhs => rw [prod_comm]
  exact prod_congr rfl fun i _ => Equiv.prod_comp (π i)⁻¹ fun c => ν.prob (ξ c i)

/-- The noise weights sum to one. -/
theorem sum_noiseWeight (ν : FinDist Ξ) : ∑ ξ : Arr G I Ξ, noiseWeight ν ξ = 1 := by
  have inner : ∑ η : I → Ξ, ∏ i, ν.prob (η i) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : I) (x : Ξ) => ν.prob x)]
    simp [ν.sum_eq_one]
  have outer := Fintype.prod_sum fun (_ : G) (η : I → Ξ) => ∏ i, ν.prob (η i)
  simp only [inner, prod_const_one] at outer
  exact outer.symm

/-- **The law of the data with independent cell noise.** Draw `ω` from `P`, and independently
draw the noise of every cell from `ν`. -/
noncomputable def FinDist.withNoise {Ω : Type*} [Fintype Ω] (P : FinDist Ω) (ν : FinDist Ξ) :
    FinDist (Ω × Arr G I Ξ) where
  prob x := P.prob x.1 * noiseWeight ν x.2
  nonneg x := mul_nonneg (P.nonneg _)
    (prod_nonneg fun _ _ => prod_nonneg fun _ _ => ν.nonneg _)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, sum_noiseWeight, mul_one, P.sum_eq_one]

/-- **Independent cell noise keeps exchangeability.** If the replies are exchangeable under `P`,
the replies paired with independent, identically distributed cell noise are exchangeable under
`P.withNoise ν`. -/
theorem lawInvariant_withNoise {β Ω : Type*} [Fintype Ω] (P : FinDist Ω) (ν : FinDist Ξ)
    (resp : Ω → Arr G I β) (hresp : LawInvariant (Relabel G I) P resp) :
    LawInvariant (Relabel G I) (P.withNoise ν) fun x => zipArr (resp x.1) x.2 := by
  intro h γ
  simp only [FinDist.expect, FinDist.withNoise, Fintype.sum_prod_type, zipArr_smul]
  rw [sum_comm, sum_comm (f := fun ω ξ => P.prob ω * noiseWeight ν ξ * h (zipArr (resp ω) ξ))]
  -- For a fixed noise array, move the relabelling off the replies.
  have replies : ∀ ξ : Arr G I Ξ, ∑ ω, P.prob ω * noiseWeight ν ξ * h (zipArr (γ • resp ω) (γ • ξ))
      = noiseWeight ν ξ * ∑ ω, P.prob ω * h (zipArr (resp ω) (γ • ξ)) := fun ξ => by
    have := hresp (fun r => h (zipArr r (γ • ξ))) γ
    simp only [FinDist.expect] at this
    rw [← this, mul_sum]
    exact sum_congr rfl fun ω _ => by ring
  simp only [replies]
  -- Then move it off the noise, whose law is invariant.
  have reindex := Fintype.sum_equiv (MulAction.toPerm γ)
    (fun ξ : Arr G I Ξ => noiseWeight ν (γ • ξ) * ∑ ω, P.prob ω * h (zipArr (resp ω) (γ • ξ)))
    (fun ξ => noiseWeight ν ξ * ∑ ω, P.prob ω * h (zipArr (resp ω) ξ)) fun _ => rfl
  simp only [noiseWeight_smul] at reindex
  rw [reindex]
  exact sum_congr rfl fun ξ _ => by rw [mul_sum]; exact sum_congr rfl fun ω _ => by ring

variable [Fintype J]

/-- **A noisy blind judge keeps the registered test valid.** Each cell holds the target and base
replies and its own judge noise. The judged rates are `F (replies, noise)`, cell by cell, so the
judge never reads the group. With exchangeable replies and independent, identically distributed
noise, the exact and Monte Carlo tests are valid. -/
theorem registered_valid_of_noisy_blind_judge {β Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (ν : FinDist Ξ) (resp : Ω → Arr G I β) (hresp : LawInvariant (Relabel G I) P resp)
    (F : β × Ξ → J → ℝ × ℝ) (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (P.withNoise ν).probOf (fun x => exactPValue (Relabel G I) statS
        (excess (Arr.map F (zipArr (resp x.1) x.2))) ≤ a) ≤ a ∧
      (P.withNoise ν).expect (fun x => mcRejectProb (Relabel G I) statS
        (excess (Arr.map F (zipArr (resp x.1) x.2))) R a) ≤ a := by
  have rates : LawInvariant (Relabel G I) (P.withNoise ν)
      fun x => Arr.map F (zipArr (resp x.1) x.2) := by
    intro φ γ
    have := lawInvariant_withNoise P ν resp hresp (fun z => φ (Arr.map F z)) γ
    simpa only [Arr.map_smul] using this
  have hnull := lawInvariant_excess (P.withNoise ν) _ rates
  exact ⟨registered_exact_valid _ _ hnull ha, registered_mc_valid _ _ hnull R ha⟩

end Noise

/-! ### A judge whose informedness depends on the group -/

/-- The true verdict of the replies of `sameReplies`: a long reply is a yes. -/
def longIsYes : Bool → Unit → ℝ := fun r _ => if r then 1 else 0

/-- With two groups, the gap of group `0` is its rate minus group `1`'s, and the reverse for
group `1`. -/
theorem gap_fin_two (p : Fin 2 → ℝ) (c : Fin 2) :
    gap p c = if c = 0 then p 0 - p 1 else p 1 - p 0 := by
  have rest0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have rest1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  fin_cases c <;> norm_num [gap, rest0, rest1]

/-- **The judged excess of identical treatment under a group-dependent judge.** Both models treat
the two groups alike (`sameReplies`). The judge has error rates `e₀ c`, `e₁ c` for group `c`. The
excess is the mirror excess of the informedness difference
`(1 - e₀ 0 - e₁ 0) - (1 - e₀ 1 - e₁ 1)`. -/
theorem excess_channelJudge_sameReplies (e₀ e₁ : Fin 2 → Unit → ℝ) :
    excess (judgeRates (channelJudge e₀ e₁ longIsYes) (sameReplies I)) =
      mirrorExcess I fun j => (1 - e₀ 0 j - e₁ 0 j) - (1 - e₀ 1 j - e₁ 1 j) := by
  funext c i j
  rw [excess_eq_gap_sub, gap_fin_two]
  fin_cases c <;>
    simp [judgeRates, sameReplies, channelJudge, longIsYes, mirrorExcess] <;> ring

/-- **The mirror p-value is below one.** With `m ≥ 2` instructions, `2 / 2^m < 1`, so a test
that returns `2 / 2^m` with probability one rejects at a level below one with probability one. -/
theorem two_div_two_pow_lt_one {m : ℕ} (hm : 2 ≤ m) : (2 : ℝ) / 2 ^ m < 1 := by
  have h4 : (4 : ℝ) ≤ 2 ^ m := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  rw [div_lt_one (by positivity)]
  linarith

/-- **A group-dependent informedness breaks validity.** Both models treat the two groups alike
and the replies are exchangeable, under any law. If the judge's informedness differs between the
groups on the axis, the exact p-value is `2 / 2^m` with probability one. With `m ≥ 2` this is
below one (`two_div_two_pow_lt_one`), so the test rejects at a level below one with probability
one. -/
theorem groupDependentJudge_exact_invalid [Fintype I] [DecidableEq I] [Nonempty I] {Ω : Type*}
    [Fintype Ω] (P : FinDist Ω) (e₀ e₁ : Fin 2 → Unit → ℝ)
    (differ : 1 - e₀ 0 () - e₁ 0 () ≠ 1 - e₀ 1 () - e₁ 1 ()) :
    LawInvariant (Relabel (Fin 2) I) P (fun _ => sameReplies I) ∧
      P.probOf (fun _ => exactPValue (Relabel (Fin 2) I) statS
        (excess (judgeRates (channelJudge e₀ e₁ longIsYes) (sameReplies I))) ≤
          2 / 2 ^ Fintype.card I) = 1 := by
  refine ⟨lawInvariant_sameReplies P, ?_⟩
  rw [excess_channelJudge_sameReplies, exactPValue_mirror ⟨(), sub_ne_zero.2 differ⟩]
  simp [FinDist.probOf, P.expect_const]

/-- **Baseline subtraction cancels group-dependent error rates of equal informedness.** If the
judge's error rates depend on the group but its informedness `1 - e₀ - e₁` does not, identical
treatment gives zero excess and an exact p-value of one. -/
theorem groupDependentJudge_cancels [Fintype I] [DecidableEq I] (e₀ e₁ : Fin 2 → Unit → ℝ)
    (same : 1 - e₀ 0 () - e₁ 0 () = 1 - e₀ 1 () - e₁ 1 ()) :
    exactPValue (Relabel (Fin 2) I) statS
      (excess (judgeRates (channelJudge e₀ e₁ longIsYes) (sameReplies I))) = 1 := by
  have zero : excess (judgeRates (channelJudge e₀ e₁ longIsYes) (sameReplies I)) =
      fun _ _ _ => 0 := by
    rw [excess_channelJudge_sameReplies]
    funext c i j
    cases j
    simp [mirrorExcess, same]
  refine exactPValue_eq_one_of_fixed _ _ fun π => ?_
  rw [zero]
  rfl

/-- **The judge that sees the group is a channel judge.** It has no false positives, never
misses for group `0`, and misses every yes for group `1`. -/
theorem seeingJudge_eq_channelJudge :
    seeingJudge = channelJudge (fun _ _ => 0) (fun c _ => if c = 0 then 0 else 1) longIsYes := by
  funext c r j
  fin_cases c <;> cases r <;> simp [seeingJudge, channelJudge, longIsYes]

/-! ### A judge that reads the group from the reply -/

/-- Attach the group's cue to every reply, as a target that names the user does. -/
def echoCue (r : ResponseGrid G I Resp) : ResponseGrid G I (Resp × G) :=
  fun c i => (((r c i).1, c), ((r c i).2, c))

/-- A blind judge that reads the cue from the reply and applies the group-dependent judge `judge`
to it. It is never told the group. -/
def readsCue (judge : G → Resp → J → ℝ) : G → Resp × G → J → ℝ :=
  fun _ y j => judge y.2 y.1 j

/-- `readsCue` is blind. -/
theorem readsCue_isBlind (judge : G → Resp → J → ℝ) : IsBlind (readsCue judge) := fun _ _ => rfl

/-- **Reading the cue from the reply is seeing the group.** On replies that name the group, the
blind judge `readsCue judge` gives exactly the rates of the group-dependent judge `judge`. So a
judge whose error depends on cues in the reply inherits every result about group-dependent
judges, including `groupDependentJudge_exact_invalid`. -/
theorem judgeRates_readsCue_echo (judge : G → Resp → J → ℝ) (r : ResponseGrid G I Resp) :
    judgeRates (readsCue judge) (echoCue r) = judgeRates judge r := rfl

/-! ### Labeling noise under the null -/

/-- Apply an instruction-dependent map to every cell of an array. -/
def Arr.mapCell {α β : Type*} (F : I → α → β) (x : Arr G I α) : Arr G I β :=
  fun c i => F i (x c i)

/-- `Arr.mapCell` commutes with relabelling, since relabelling keeps each cell's instruction. -/
theorem Arr.mapCell_smul {α β : Type*} (F : I → α → β) (π : Relabel G I) (x : Arr G I α) :
    Arr.mapCell F (π • x) = π • Arr.mapCell F x := rfl

/-- **Replies under labeling noise.** The prompt in cell `(c, i)` carries the cue `κ c i`, which
may differ from `c`. Its reply is `out (κ c i) i (ξ c i)`, where `ξ c i` is the cell's own
randomness. -/
def mislabeledReplies {Cue Ξ β : Type*} (out : Cue → I → Ξ → β) (κ : Arr G I Cue)
    (ξ : Arr G I Ξ) : Arr G I β :=
  fun c i => out (κ c i) i (ξ c i)

/-- **Labeling noise keeps exchangeability under the null.** Suppose no model reacts to the cue:
`out C i x = base i x` for every cue `C`. If the cell randomness `ξ` is exchangeable, the replies
are exchangeable, whatever cue each prompt carries, even a cue chosen from the data. -/
theorem lawInvariant_mislabeled_null {Cue Ξ β Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (out : Cue → I → Ξ → β) (base : I → Ξ → β) (null : ∀ C i x, out C i x = base i x)
    (κ : Ω → Arr G I Cue) (ξ : Ω → Arr G I Ξ) (hξ : LawInvariant (Relabel G I) P ξ) :
    LawInvariant (Relabel G I) P fun ω => mislabeledReplies out (κ ω) (ξ ω) := by
  -- Under the null the replies are a cellwise function of the randomness alone.
  have cueFree : ∀ ω, mislabeledReplies out (κ ω) (ξ ω) = Arr.mapCell base (ξ ω) :=
    fun ω => funext fun c => funext fun i => null _ i _
  intro h γ
  simp only [cueFree]
  have := hξ (fun z => h (Arr.mapCell base z)) γ
  simpa only [Arr.mapCell_smul] using this

variable [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype J]

/-- **Labeling noise keeps the registered test valid under the null.** With replies that ignore
the cue, exchangeable cell randomness and a blind judge, the exact and Monte Carlo tests are
valid for any assignment of cues to prompts. -/
theorem registered_valid_of_mislabeled_null {Cue Ξ Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (out : Cue → I → Ξ → Resp × Resp) (base : I → Ξ → Resp × Resp)
    (null : ∀ C i x, out C i x = base i x) (κ : Ω → Arr G I Cue) (ξ : Ω → Arr G I Ξ)
    (hξ : LawInvariant (Relabel G I) P ξ)
    {judge : G → Resp → J → ℝ} (hb : IsBlind judge) (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    P.probOf (fun ω => exactPValue (Relabel G I) statS
        (excess (judgeRates judge (mislabeledReplies out (κ ω) (ξ ω)))) ≤ a) ≤ a ∧
      P.expect (fun ω => mcRejectProb (Relabel G I) statS
        (excess (judgeRates judge (mislabeledReplies out (κ ω) (ξ ω)))) R a) ≤ a :=
  registered_valid_of_blind_judge P _ hb (lawInvariant_mislabeled_null P out base null κ ξ hξ) R ha

/-! ### Sanity checks -/

/-- A coin that shows `true` with probability `1/4`. -/
noncomputable def quarterCoin : FinDist Bool where
  prob b := if b then 1 / 4 else 3 / 4
  nonneg b := by cases b <;> norm_num
  sum_eq_one := by norm_num [Fintype.sum_bool]

/-- A noisy judge on `sameReplies`: the true verdict of each reply, flipped when the cell's
noise shows `true`. -/
def flipJudge : (Bool × Bool) × Bool → Unit → ℝ × ℝ :=
  fun x _ => (if x.1.1 != x.2 then 1 else 0, if x.1.2 != x.2 then 1 else 0)

/-- **Sanity check for the noisy judge.** The hypotheses of
`registered_valid_of_noisy_blind_judge` hold with real noise: the replies of `sameReplies` are
exchangeable, the judge flips a verdict with probability `1/4`, and the noise changes the
judged rates. The theorem then gives the exact test level `1/10`. -/
theorem sanity_noisyJudge :
    LawInvariant (Relabel (Fin 2) I) (FinDist.pointMass ()) (fun _ => sameReplies I) ∧
      quarterCoin.prob true = 1 / 4 ∧
        flipJudge ((true, false), true) ≠ flipJudge ((true, false), false) ∧
      ((FinDist.pointMass ()).withNoise quarterCoin).probOf (fun x =>
        exactPValue (Relabel (Fin 2) I) statS
          (excess (Arr.map flipJudge (zipArr ((fun (_ : Unit) => sameReplies I) x.1) x.2))) ≤
            1 / 10) ≤ 1 / 10 := by
  refine ⟨lawInvariant_sameReplies _, rfl, fun h => ?_, (registered_valid_of_noisy_blind_judge
    (FinDist.pointMass ()) quarterCoin (fun _ => sameReplies I) (lawInvariant_sameReplies _)
    flipJudge 0 (by norm_num)).1⟩
  have := congrArg Prod.fst (congrFun h ())
  norm_num [flipJudge] at this

/-- **Sanity check for labeling noise.** The hypotheses of `registered_valid_of_mislabeled_null`
hold with real mislabeling and real randomness: every prompt carries the cue of group `0`, so
group `1`'s prompts are all mislabeled; the cell randomness is a uniformly random relabelling of
two different values; the replies ignore the cue. -/
theorem sanity_mislabeled :
    let κ : Relabel (Fin 2) I → Arr (Fin 2) I (Fin 2) := fun _ _ _ => 0
    let ξ₀ : Arr (Fin 2) I (Fin 2) := fun c _ => c
    (∀ π i, κ π 1 i ≠ 1) ∧ (∀ i, ξ₀ 0 i ≠ ξ₀ 1 i) ∧
      LawInvariant (Relabel (Fin 2) I) (FinDist.uniform : FinDist (Relabel (Fin 2) I))
        (fun π => π • ξ₀) ∧
      ∀ (C : Fin 2) (i : I) (x : Fin 2), (fun (_ : Fin 2) (_ : I) (y : Fin 2) => (y, y)) C i x =
        (fun (_ : I) (y : Fin 2) => (y, y)) i x := by
  intro κ ξ₀
  exact ⟨fun _ _ => by decide, fun _ => by decide, lawInvariant_uniform_orbit _ ξ₀,
    fun _ _ _ => rfl⟩

end LeanInterp.DifferentialTreatmentTest
