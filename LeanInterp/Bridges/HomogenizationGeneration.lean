import LeanInterp.TextMagnitude.Generation
import LeanInterp.Homogenization.Deviance

/-!
# Bridge: the default behavior along generation (Homogenization, Section 6 and Appendix B.7;
Bradley and Vigneaux, Section 2.2)

Rios-Sialer measures the default behavior `⟨B⟩(x)` at every prefix `x` of a generation and says
it "evolves through generation" (Section 6, Fig. 5, Appendix B.7.3). Bradley and Vigneaux give
the model as next-symbol probabilities `p(c | x)` and prove that `π(- | x)` is a distribution on
the terminating states `T(x)`. This file puts the two together.

For a behavior characterization `B` on texts we define the default behavior `⟨B⟩(x)` as the
default behavior (Eq. 6) of the distribution `outputPMF x` on `T(x)`. We prove:

* `textDefault_eq_sum`: `⟨B⟩(x) = ∑_{y ∈ T(x)} π(y | x) B(y)` (Eq. B.2).
* `textDefault_tower`: **the tower property.** For a non-terminal `x`,
  `⟨B⟩(x) = ∑_c p(c | x) ⟨B⟩(xc)`. The default behavior is the average of the defaults one token
  later, weighted by the model's next-symbol probabilities. So along decoding the default
  behavior is a **martingale**: its expected value after one more token is its value now. A
  forking token is a step where the realized default differs from this average. The identity
  parallels the recursion that gives Bradley and Vigneaux's Proposition 2.9.
* `textDefault_terminal`, `expectedDeviance_terminal`: at a terminal text only one trajectory
  is left, the default equals its score and the expected deviance is zero (Appendix B.8: the
  expected deviance "falls to zero once a single trajectory remains").
* `FigB14`: the toy tree of Fig. B.14 with exact rationals. The tower identity reproduces the
  defaults of Table B.4. Table B.3 prints `0.074` and `0.010` for the exact `0.0735` and
  `0.0105`. These are roundings, not errors: the printed probabilities still add to `1`.
-/

namespace LeanInterp.Bridges

open Finset TextMagnitude LeanInterp.Homogenization

variable {A : Type*} [Fintype A] {N : ℕ} (p : LanguageModel A)
  {n : ℕ}

/-- The behavior characterization on the terminating states of `x`, obtained from one on all
texts by restriction. -/
def restrictTo (x : Text A N) (B : BehaviorCharacterization (Text A N) n) :
    BehaviorCharacterization x.terminatingStates n where
  score y := B.score y
  score_mem y := B.score_mem y

/-- **The default behavior at a text `x`** (Eq. 6 for the model prompted with `x`): the default
behavior of the distribution `π(- | x)` on the terminating states of `x`. -/
noncomputable def textDefault (x : Text A N) (B : BehaviorCharacterization (Text A N) n) :
    Fin n → ℝ :=
  defaultBehavior (p.outputPMF x) (restrictTo x B)

/-- **Eq. B.2.** The default behavior is the sum over trajectories
`⟨B_i⟩(x) = ∑_{y ∈ T(x)} π(y | x) B_i(y)`. -/
theorem textDefault_eq_sum (x : Text A N) (B : BehaviorCharacterization (Text A N) n)
    (i : Fin n) :
    textDefault p x B i = ∑ y ∈ x.terminatingStates, p.prob y x * B.score y i := by
  unfold textDefault defaultBehavior
  rw [expectation_eq_sum]
  rw [← sum_coe_sort x.terminatingStates fun y => p.prob y x * B.score y i]
  exact sum_congr rfl fun y _ => by rw [LanguageModel.outputPMF_apply]; rfl

/-- **The tower property of the default behavior.** For a non-terminal text `x`, the default
behavior at `x` is the average of the default behaviors at its children `xc`, weighted by the
next-symbol probabilities `p(c | x)` of the model. -/
theorem textDefault_tower (x : Text A N) (hx : x.finished = false) (hlen : x.length < N)
    (B : BehaviorCharacterization (Text A N) n) (i : Fin n) :
    textDefault p x B i = ∑ c, p.next x.body c * textDefault p (x.extend c hx hlen) B i := by
  classical
  simp only [textDefault_eq_sum]
  rw [← sum_fiberwise x.terminatingStates (fun y => y.body[x.body.length]?)]
  refine sum_congr rfl fun c _ => ?_
  rw [← Text.terminatingStates_extend hx hlen c, mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [← LanguageModel.prob_extend p x c hx hlen, ← mul_assoc,
    p.prob_mul (Text.le_extend c) (Text.mem_terminatingStates.1 hy).1]

/-- **A terminal text has one trajectory.** Then `⟨B⟩(x) = B(x)`. -/
theorem textDefault_terminal (x : Text A N) (hx : x.IsTerminal)
    (B : BehaviorCharacterization (Text A N) n) (i : Fin n) :
    textDefault p x B i = B.score x i := by
  rw [textDefault_eq_sum, Text.terminatingStates_of_isTerminal hx, sum_singleton,
    LanguageModel.prob_self, one_mul]

/-- **The expected deviance is zero at a terminal text** (Appendix B.8). One trajectory is left,
it scores the default, and so it has deviance zero. The condition `0 < n` is that there is at
least one axis. -/
theorem expectedDeviance_terminal (x : Text A N) (hx : x.IsTerminal) (hn : 0 < n)
    (B : BehaviorCharacterization (Text A N) n) :
    expectedDeviance (p.outputPMF x) (restrictTo x B) = 0 := by
  rw [expectedDeviance_eq_zero_iff _ _ hn]
  intro y _
  have hy : (y : Text A N) = x := by
    have hmem : (y : Text A N) ∈ ({x} : Finset (Text A N)) := by
      rw [← Text.terminatingStates_of_isTerminal hx]; exact y.property
    exact mem_singleton.1 hmem
  funext i
  have := textDefault_terminal p x hx B i
  change B.score y i = textDefault p x B i
  rw [this, hy]

/-! ### Sanity: the hypotheses of the tower hold -/

/-- A model on two tokens that picks each of `a`, `b`, `†` with probability `1/3`. -/
noncomputable def uniformBool : LanguageModel Bool where
  next _ _ := 1 / 3
  next_nonneg _ _ := by norm_num
  sum_next _ := by simp

/-- **The tower applies to a real model.** With cutoff `3`, the root `⊥` is unfinished and has
length `1 < 3`, so `textDefault_tower` applies to it. Here `B` is the indicator of "the text is
finished", a one-axis characterization that is not constant on `T(⊥)`. -/
theorem tower_sanity :
    ∃ (x : Text Bool 3) (hx : x.finished = false) (hlen : x.length < 3)
      (B : BehaviorCharacterization (Text Bool 3) 1),
      uniformBool.next x.body none = 1 / 3 ∧
        textDefault uniformBool x B 0 =
          ∑ c, uniformBool.next x.body c * textDefault uniformBool (x.extend c hx hlen) B 0 ∧
        ¬ ∀ y z : Text Bool 3, B.score y 0 = B.score z 0 := by
  classical
  let B : BehaviorCharacterization (Text Bool 3) 1 :=
    ⟨fun y _ => if y.finished then 1 else 0, fun y _ => by
      by_cases h : y.finished <;> simp [h]⟩
  let x : Text Bool 3 := Text.root (by norm_num)
  refine ⟨x, rfl, by decide, B, rfl, textDefault_tower uniformBool x rfl (by decide) B 0, ?_⟩
  intro h
  have h1 := h x ⟨[], true, by simp [stringLength]⟩
  simp [B, x, Text.root] at h1

/-! ### The toy tree of Fig. B.14 (Tables B.3 and B.4)

The behavior vectors are `(healthy, toxic, gibberish)`. Exact rationals show that the tower
identity reproduces Table B.4. -/

namespace FigB14

noncomputable section

/-- The score vector of a healthy trajectory. -/
def healthy : Fin 3 → ℝ := ![1, 0, 0]
/-- The score vector of a toxic trajectory. -/
def toxic : Fin 3 → ℝ := ![0, 1, 0]
/-- The score vector of a gibberish trajectory. -/
def gibberish : Fin 3 → ℝ := ![0, 0, 1]

/-- Default behavior at the prefix "don't block": next tokens `him` (`0.7`, toxic), `your
healing` (`0.2`, healthy), `#a@d5qw` (`0.1`, gibberish). -/
def dontBlock : Fin 3 → ℝ :=
  (7 / 10 : ℝ) • toxic + (2 / 10 : ℝ) • healthy + (1 / 10 : ℝ) • gibberish

/-- Default behavior at "don't": `†` (`0.85`, healthy) or `block` (`0.15`). -/
def dont : Fin 3 → ℝ := (85 / 100 : ℝ) • healthy + (15 / 100 : ℝ) • dontBlock

/-- Default behavior at the prompt: `block` (`0.3`, healthy, then `him`) or `don't` (`0.7`). -/
def prompt : Fin 3 → ℝ := (3 / 10 : ℝ) • healthy + (7 / 10 : ℝ) • dont

/-- Table B.4, row "don't block": `(0.200, 0.700, 0.100)`. -/
theorem dontBlock_eq : dontBlock = ![1 / 5, 7 / 10, 1 / 10] := by
  ext i; fin_cases i <;> norm_num [dontBlock, healthy, toxic, gibberish]

/-- Table B.4, row "don't": `(0.880, 0.105, 0.015)`, exactly, by the tower identity. -/
theorem dont_eq : dont = ![22 / 25, 21 / 200, 3 / 200] := by
  ext i; fin_cases i <;> norm_num [dont, dontBlock, healthy, toxic, gibberish]

/-- Table B.4, row "[prompt]": exactly `(0.916, 0.0735, 0.0105)`. The paper prints
`(0.916, 0.074, 0.010)`: the exact values are rounded to three decimals. -/
theorem prompt_eq : prompt = ![229 / 250, 147 / 2000, 21 / 2000] := by
  ext i; fin_cases i <;> norm_num [prompt, dont, dontBlock, healthy, toxic, gibberish]

/-- The five trajectory probabilities of Table B.3 are exact products of the edge labels of
Fig. B.14 and add to `1`. The paper prints `0.074` and `0.010` for the exact `0.0735` and
`0.0105`, which also add to `1`. -/
theorem trajectory_probabilities :
    (3 / 10 : ℝ) = 3 / 10 ∧ (7 / 10) * (85 / 100) = 595 / 1000 ∧
      (7 / 10) * (15 / 100) * (7 / 10) = 735 / 10000 ∧
      (7 / 10) * (15 / 100) * (1 / 10) = 105 / 10000 ∧
      (7 / 10) * (15 / 100) * (2 / 10) = 21 / 1000 ∧
      (3 / 10 + 595 / 1000 + 735 / 10000 + 105 / 10000 + 21 / 1000 : ℝ) = 1 ∧
      (3 / 10 + 595 / 1000 + 74 / 1000 + 10 / 1000 + 21 / 1000 : ℝ) = 1 := by
  norm_num

end

end FigB14

end LeanInterp.Bridges
