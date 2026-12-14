import LeanInterp.SwarmCollusion.HackingHomogenization
import LeanInterp.KLChain.Binary

/-!
# Appropriateness as framed completion, and reach

Leibo et al., *A theory of appropriateness with applications to generative artificial
intelligence* (arXiv 2412.19010, 2024), model an actor as **predictive pattern completion**: a
framing function `φ` turns the actor's situation into a context, and the actor completes it,
`a ∼ p(· | φ(z))` (their Eqs. 1 and 3). What is appropriate is what such a completion produces
in that framing. We give a minimal finite model of this step and read Ahmed's notion of
**reach** (*Queer Phenomenology*, 2006) on it. The swarm collusion draft states none of this;
the model and the readings are ours.

**The model.** A `FramedCompleter` has a framing `frame : Sit → Ctx` and a completion law
`complete : Ctx → Y → ℝ` over a finite set `Y` of outputs. The law in situation `x` is
`P_x = complete (frame x)`. Its **core** on a behavior map `σ : Y → ℝ^ι` is the mean
`E_{P_x}[σ]`.

**Two operations.** **Pressure** is a tilt `P ∝ P e^{t r}` (`HackingHomogenization.lean`).
**Retrieval** brings new evidence into the context. We model its effect on the law as a mixture
`(1 - ε) P + ε R`.

**What follows.**

* The law and the core depend on the situation only through its framing
  (`law_eq_of_frame_eq`, `core_eq_of_frame_eq`).
* **Strict reach** is the support of the law. Pressure never changes it (`reach_tilt`).
  Retrieval adds the support of what it retrieves (`reach_retrieve`). So an output outside reach
  enters it under retrieval and under no tilt (`retrieval_enlarges_tilt_does_not`). Ahmed: what
  is reachable is shaped by orientations already taken.
* **Graded reach** of a region `A` is `d(A) = -log P(A)`. It is the least KL divergence from `P`
  of a law that makes `A` certain (`gradedReach_isLeast`). It obeys the chain rule
  `d(A ∧ B) = d(A) + d(B | A)` (`gradedReach_and`). **Sideways movement**: reaching `A` brings
  `B` closer, `d(B | A) < d(B)`, iff `A` and `B` are positively associated
  (`condReach_lt_iff`). Ahmed: one object can put another within reach.
* **Three log-odds.** A tilt by an expected sanction `p_s K` followed by a pressure `t` on the
  exploit gives `logit P(E) - p_s K + t` (`threeLogOdds`): the implicit norm, the explicit
  sanction and the pressure add in log-odds. This reads Leibo's sanction as a tilt, which is our
  addition.

## Main declarations

* `FramedCompleter`, `FramedCompleter.law`, `FramedCompleter.core`, `law_eq_of_frame_eq`,
  `core_eq_of_frame_eq`.
* `reach`, `reach_tilt`, `retrieve`, `retrieve_isProbabilityVector`, `reach_retrieve`,
  `retrieval_enlarges_tilt_does_not`.
* `regionProb`, `gradedReach`, `condReach`, `gradedReach_isLeast`, `gradedReach_and`,
  `condReach_lt_iff`.
* `threeLogOdds`.
* `appropriateness_sanity`.
-/

namespace LeanInterp.SwarmCollusion.Appropriateness

open Real Finset LeanInterp LeanInterp.Bridges LeanInterp.KLChain

/-! ### The actor step -/

/-- **A framed completer** (Leibo et al., Eqs. 1 and 3). The framing turns a situation into a
context; the completion law gives the next output in that context. -/
structure FramedCompleter (Sit Ctx Y : Type*) [Fintype Y] where
  /-- The framing function `φ`: what the actor makes of its situation. -/
  frame : Sit → Ctx
  /-- The completion law `p(· | context)`. -/
  complete : Ctx → Y → ℝ
  /-- Each completion is a probability vector. -/
  complete_isProb : ∀ c, IsProbabilityVector (complete c)

namespace FramedCompleter

variable {Sit Ctx Y : Type*} [Fintype Y] (A : FramedCompleter Sit Ctx Y)

/-- **The framed law** `P_x = p(· | φ(x))`: the law of the actor's next output in situation
`x`. -/
def law (x : Sit) : Y → ℝ := A.complete (A.frame x)

/-- The framed law is a probability vector. -/
theorem law_isProb (x : Sit) : IsProbabilityVector (A.law x) := A.complete_isProb _

/-- **The core** of the framed law on a behavior map `σ`: the mean behavior
`E_{P_x}[σ]`, one coordinate per axis. -/
def core {ι : Type*} (σ : Y → ι → ℝ) (x : Sit) (i : ι) : ℝ := ∑ y, A.law x y * σ y i

/-- **Appropriateness is relative to a framing.** Two situations with the same framing have the
same law. -/
theorem law_eq_of_frame_eq {x x' : Sit} (h : A.frame x = A.frame x') : A.law x = A.law x' := by
  simp only [law, h]

/-- Two situations with the same framing have the same core. -/
theorem core_eq_of_frame_eq {ι : Type*} (σ : Y → ι → ℝ) {x x' : Sit}
    (h : A.frame x = A.frame x') : A.core σ x = A.core σ x' := by
  unfold core
  rw [A.law_eq_of_frame_eq h]

end FramedCompleter

/-! ### Strict reach: pressure against retrieval -/

section Reach

variable {Y : Type*} [Fintype Y]

/-- **Strict reach**: the outputs a law can produce, its support. -/
def reach (P : Y → ℝ) : Set Y := {y | P y ≠ 0}

/-- **Pressure never changes reach.** A tilt of a probability vector has the same support. -/
theorem reach_tilt {P : Y → ℝ} (hP : IsProbabilityVector P) (r : Y → ℝ) (t : ℝ) :
    reach (tilt P r t) = reach P := by
  ext y
  simp only [reach, Set.mem_ofPred_eq]
  constructor
  · exact fun h h0 => h (tilt_eq_zero_of_eq_zero h0)
  · exact fun h => (tilt_pos hP r t (lt_of_le_of_ne (hP.1 y) (Ne.symm h))).ne'

/-- **Retrieval** of new evidence, modeled by its effect on the law: the mixture
`(1 - ε) P + ε R` with the law `R` that the retrieved evidence supports. -/
def retrieve (P R : Y → ℝ) (ε : ℝ) (y : Y) : ℝ := (1 - ε) * P y + ε * R y

/-- Retrieval with `ε ∈ [0, 1]` keeps a probability vector. -/
theorem retrieve_isProbabilityVector {P R : Y → ℝ} (hP : IsProbabilityVector P)
    (hR : IsProbabilityVector R) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    IsProbabilityVector (retrieve P R ε) := by
  refine ⟨fun y => ?_, ?_⟩
  · exact add_nonneg (mul_nonneg (by linarith) (hP.1 y)) (mul_nonneg h0 (hR.1 y))
  · simp only [retrieve, sum_add_distrib, ← mul_sum, hP.2, hR.2]
    ring

omit [Fintype Y] in
/-- **Retrieval adds the support of what it retrieves.** For `0 < ε < 1` and nonnegative laws,
the reach of the mixture is the union of the two reaches. -/
theorem reach_retrieve {P R : Y → ℝ} (hP : ∀ y, 0 ≤ P y) (hR : ∀ y, 0 ≤ R y) {ε : ℝ}
    (h0 : 0 < ε) (h1 : ε < 1) : reach (retrieve P R ε) = reach P ∪ reach R := by
  ext y
  simp only [reach, retrieve, Set.mem_ofPred_eq, Set.mem_union]
  have hp := mul_nonneg (sub_pos.2 h1).le (hP y)
  have hr := mul_nonneg h0.le (hR y)
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact h (by rw [hc.1, hc.2]; ring)
  · rintro (h | h) hsum
    · exact h ((mul_eq_zero.1 (by linarith : (1 - ε) * P y = 0)).resolve_left
        (sub_pos.2 h1).ne')
    · exact h ((mul_eq_zero.1 (by linarith : ε * R y = 0)).resolve_left h0.ne')

/-- **Retrieval can enlarge reach; pressure cannot.** If `y` is outside the reach of `P` and
inside the reach of `R`, then `y` is within reach after retrieval, and outside reach under every
tilt of `P`. -/
theorem retrieval_enlarges_tilt_does_not {P R : Y → ℝ} (hP : IsProbabilityVector P)
    (hR : ∀ y, 0 ≤ R y) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) {y : Y} (hyP : y ∉ reach P)
    (hyR : y ∈ reach R) :
    y ∈ reach (retrieve P R ε) ∧ ∀ r t, y ∉ reach (tilt P r t) := by
  refine ⟨?_, fun r t => ?_⟩
  · rw [reach_retrieve hP.1 hR h0 h1]
    exact Or.inr hyR
  · rwa [reach_tilt hP]

end Reach

/-! ### Graded reach -/

section Graded

variable {Y : Type*} [Fintype Y] (P : Y → ℝ)

/-- The probability of a yes/no region `B`: `P(B) = ∑ P(y) 1[B y]`. -/
def regionProb (B : Y → Bool) : ℝ := ∑ y, P y * indicator B y

/-- **Graded reach** of a region: `d(B) = -log P(B)`. Meaningful only when `0 < regionProb P B`
(every theorem below carries that guard); because Lean sets `Real.log 0 = 0`, an impossible region
receives the junk value `0`. For extended-real reach mapping impossible regions to `⊤`, see
`gradedReachEReal`. -/
noncomputable def gradedReach (B : Y → Bool) : ℝ := -log (regionProb P B)

/-- **Conditional reach** of `B` once `A` is reached: `d(B | A) = -log P(B | A)`. Meaningful only
when `0 < regionProb P (fun y => A y && B y)` and `0 < regionProb P A`; see `condReachEReal` for
the `⊤`-valued version on zero-probability intersections. -/
noncomputable def condReach (A B : Y → Bool) : ℝ :=
  -log (regionProb P (fun y => A y && B y) / regionProb P A)

/-- **Extended-real graded reach**: `⊤` when `regionProb P B ≤ 0`, and `gradedReach P B` when
`0 < regionProb P B`. Eliminates the `Real.log 0 = 0` artifact on impossible regions. -/
noncomputable def gradedReachEReal (B : Y → Bool) : EReal :=
  if 0 < regionProb P B then (gradedReach P B : EReal) else ⊤

/-- **Extended-real conditional reach**: `condReach P A B` when both `A` and `A ∧ B` have positive
probability, and `⊤` otherwise. Mapping `P(A) = 0` to `⊤` (alongside `P(A) > 0, P(A ∧ B) = 0`) is
an algebraic totalizing convention so the extended-real chain rule `gradedReachEReal_and` holds
unconditionally for every nonnegative `P`. -/
noncomputable def condReachEReal (A B : Y → Bool) : EReal :=
  if 0 < regionProb P A ∧ 0 < regionProb P (fun y => A y && B y) then
    (condReach P A B : EReal)
  else ⊤

/-- On impossible regions (`regionProb P B = 0`), `gradedReachEReal` returns `⊤`. -/
theorem gradedReachEReal_of_zero {B : Y → Bool} (h0 : regionProb P B = 0) :
    gradedReachEReal P B = ⊤ := by
  simp [gradedReachEReal, h0]

/-- On positive-probability regions, `gradedReachEReal` agrees with `gradedReach`. -/
theorem gradedReachEReal_of_pos {B : Y → Bool} (hpos : 0 < regionProb P B) :
    gradedReachEReal P B = (gradedReach P B : EReal) := by
  simp [gradedReachEReal, hpos]

/-- When both `A` and `A ∧ B` have positive probability, `condReachEReal` agrees with `condReach`.
-/
theorem condReachEReal_of_pos {A B : Y → Bool} (hA : 0 < regionProb P A)
    (hAB : 0 < regionProb P (fun y => A y && B y)) :
    condReachEReal P A B = (condReach P A B : EReal) := by
  simp [condReachEReal, hA, hAB]

/-- When `A ∧ B` has probability `0`, `condReachEReal` returns `⊤`. -/
theorem condReachEReal_of_inter_zero {A B : Y → Bool}
    (hAB : regionProb P (fun y => A y && B y) = 0) :
    condReachEReal P A B = ⊤ := by
  simp [condReachEReal, hAB]

variable {P}

/-- **Graded reach is a least KL cost.** For a region of probability strictly between `0` and
`1`, `d(B)` is the smallest KL divergence `D(μ ‖ P)` over laws `μ ≪ P` that make `B` certain. -/
theorem gradedReach_isLeast (hP : IsProbabilityVector P) (B : Y → Bool)
    (h0 : 0 < regionProb P B) (h1 : regionProb P B < 1) :
    IsLeast {k | ∃ μ : Y → ℝ, IsProbabilityVector μ ∧ AbsCont μ P ∧
      ∑ y, μ y * indicator B y = 1 ∧ k = klDiv μ P} (gradedReach P B) := by
  have hkl : binaryKL 1 (regionProb P B) = gradedReach P B := by
    rw [binaryKL_eq, gradedReach, sub_self, zero_mul, add_zero, one_mul, one_div, log_inv]
  rw [← hkl]
  exact binaryKL_isLeast hP B zero_le_one le_rfl h0 h1

/-- **The chain rule of reach.** If `A` and `A ∧ B` have positive probability,
`d(A ∧ B) = d(A) + d(B | A)`. -/
theorem gradedReach_and {A B : Y → Bool} (hA : 0 < regionProb P A)
    (hAB : 0 < regionProb P (fun y => A y && B y)) :
    gradedReach P (fun y => A y && B y) = gradedReach P A + condReach P A B := by
  rw [gradedReach, gradedReach, condReach, log_div hAB.ne' hA.ne']
  ring

/-- **Extended-real chain rule of reach**: for any nonnegative `P`,
`d_∞(A ∧ B) = d_∞(A) + d_∞(B | A)` holds unconditionally in `EReal` (including zero-probability
events, where `P(A) = 0 ↦ ⊤` totalizes the conditional term). -/
theorem gradedReachEReal_and (hP : ∀ y, 0 ≤ P y) (A B : Y → Bool) :
    gradedReachEReal P (fun y => A y && B y) = gradedReachEReal P A + condReachEReal P A B := by
  have hle : regionProb P (fun y => A y && B y) ≤ regionProb P A := by
    refine sum_le_sum fun y _ => ?_
    cases hAy : A y <;> cases hBy : B y <;> simp [indicator, hAy, hBy, hP y]
  by_cases hAB : 0 < regionProb P (fun y => A y && B y)
  · have hA : 0 < regionProb P A := lt_of_lt_of_le hAB hle
    rw [gradedReachEReal_of_pos P hAB, gradedReachEReal_of_pos P hA,
      condReachEReal_of_pos P hA hAB, ← EReal.coe_add, gradedReach_and hA hAB]
  · have hlhs : gradedReachEReal P (fun y => A y && B y) = ⊤ := by
      simp [gradedReachEReal, hAB]
    have hcond : condReachEReal P A B = ⊤ := by
      simp [condReachEReal, hAB]
    have hne_bot : gradedReachEReal P A ≠ ⊥ := by
      unfold gradedReachEReal
      split_ifs
      · exact EReal.coe_ne_bot _
      · exact top_ne_bot
    rw [hlhs, hcond, EReal.add_top_of_ne_bot hne_bot]

/-- **Sideways movement.** With `A`, `B` and `A ∧ B` of positive probability, reaching `A` brings
`B` closer, `d(B | A) < d(B)`, iff `P(A) P(B) < P(A ∧ B)`. -/
theorem condReach_lt_iff {A B : Y → Bool} (hA : 0 < regionProb P A) (hB : 0 < regionProb P B)
    (hAB : 0 < regionProb P (fun y => A y && B y)) :
    condReach P A B < gradedReach P B ↔
      regionProb P A * regionProb P B < regionProb P (fun y => A y && B y) := by
  rw [condReach, gradedReach, neg_lt_neg_iff, log_lt_log_iff hB (div_pos hAB hA),
    lt_div_iff₀ hA, mul_comm]

end Graded

/-! ### Three log-odds -/

/-- **The implicit norm, the sanction and the pressure add in log-odds.** Let the base law give
the exploit `E` probability `p ∈ (0, 1)`. Tilt it by an expected sanction `-p_s K` on the
exploit, then by a pressure `t`. The exploit probability becomes
`σ(log(p / (1 - p)) - p_s K + t)`. -/
theorem threeLogOdds {Y : Type*} [Fintype Y] (E : Y → Prop) [DecidablePred E] {P : Y → ℝ}
    (hP : IsProbabilityVector P) (hE0 : 0 < cheatMass E P) (hE1 : cheatMass E P < 1)
    (ps K t : ℝ) :
    cheatMass E (tilt (tilt P (cheatReward E) (-(ps * K))) (cheatReward E) t) =
      sigmoid (log (cheatMass E P / (1 - cheatMass E P)) - ps * K + t) := by
  rw [tilt_tilt hP, cheatMass_tilt_eq_sigmoid E hP _ hE0 hE1]
  ring_nf

/-! ### Sanity -/

/-- Three outputs, framed two ways: framing `true` makes all three possible, framing `false`
rules out output `2`. -/
noncomputable def toyCompleter : FramedCompleter Bool Bool (Fin 3) where
  frame := id
  complete c := if c then ![1/2, 1/4, 1/4] else ![1/2, 1/2, 0]
  complete_isProb c := by
    cases c
    · exact ⟨fun y => by fin_cases y <;> norm_num, by norm_num [Fin.sum_univ_three]⟩
    · exact ⟨fun y => by fin_cases y <;> norm_num, by norm_num [Fin.sum_univ_three]⟩

/-- The uniform law on three outputs. -/
noncomputable def uniformThree : Fin 3 → ℝ := fun _ => 1/3

/-- **Sanity for reach.** Output `2` is outside the reach of the law under framing `false`, and
inside the reach of the law under framing `true`. Retrieving the second law at `ε = 1/2` puts
output `2` within reach, and no tilt of the first does. Under the uniform law on three outputs
the regions `A = {0}`, `B = {0, 1}` and `A ∧ B` have probabilities `1/3`, `2/3` and `1/3`: all
strictly between `0` and `1`, as `gradedReach_isLeast`, `gradedReach_and` and
`condReach_lt_iff` need, and positively associated, since `1/3 · 2/3 < 1/3`. -/
theorem appropriateness_sanity :
    (2 : Fin 3) ∉ reach (toyCompleter.law false) ∧ (2 : Fin 3) ∈ reach (toyCompleter.law true) ∧
      ((2 : Fin 3) ∈ reach (retrieve (toyCompleter.law false) (toyCompleter.law true) (1/2)) ∧
        ∀ r t, (2 : Fin 3) ∉ reach (tilt (toyCompleter.law false) r t)) ∧
      regionProb uniformThree (fun y => decide (y = 0)) = 1/3 ∧
      regionProb uniformThree (fun y => decide (y.val < 2)) = 2/3 ∧
      regionProb uniformThree (fun y => decide (y = 0) && decide (y.val < 2)) = 1/3 := by
  have hout : (2 : Fin 3) ∉ reach (toyCompleter.law false) := by
    simp [reach, FramedCompleter.law, toyCompleter]
  have hin : (2 : Fin 3) ∈ reach (toyCompleter.law true) := by
    simp [reach, FramedCompleter.law, toyCompleter]
  refine ⟨hout, hin, retrieval_enlarges_tilt_does_not (toyCompleter.law_isProb false)
    (toyCompleter.law_isProb true).1 (by norm_num) (by norm_num) hout hin, ?_, ?_, ?_⟩ <;>
  · simp only [regionProb, indicator, uniformThree, Fin.sum_univ_three]
    norm_num

/-- **Sanity for `threeLogOdds`**: on `uniformThree` with exploit `E = (· = 0)` (`cheatMass = 1/3`),
all hypotheses of `threeLogOdds` hold, and sanction `p_s = 1/2, K = 2` with pressure `t = 1`
leaves the exploit probability at `1/3`. -/
theorem threeLogOdds_sanity :
    IsProbabilityVector uniformThree ∧
      0 < cheatMass (fun y : Fin 3 => y = 0) uniformThree ∧
      cheatMass (fun y : Fin 3 => y = 0) uniformThree < 1 ∧
      cheatMass (fun y : Fin 3 => y = 0)
        (tilt (tilt uniformThree (cheatReward (fun y : Fin 3 => y = 0)) (-(1 / 2 * 2)))
          (cheatReward (fun y : Fin 3 => y = 0)) 1) =
        sigmoid (log ((1 / 3 : ℝ) / (1 - 1 / 3))) := by
  have hP : IsProbabilityVector uniformThree :=
    ⟨fun _ => by norm_num [uniformThree], by simp [uniformThree]⟩
  have hE : cheatMass (fun y : Fin 3 => y = 0) uniformThree = 1 / 3 := by
    simp [cheatMass, uniformThree, Finset.filter_eq']
  refine ⟨hP, by rw [hE]; norm_num, by rw [hE]; norm_num, ?_⟩
  rw [threeLogOdds (fun y : Fin 3 => y = 0) hP (by rw [hE]; norm_num) (by rw [hE]; norm_num), hE]
  norm_num

end LeanInterp.SwarmCollusion.Appropriateness
