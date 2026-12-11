import LeanInterp.Common.Expectation
import LeanInterp.Common.DStoch
import LeanInterp.Common.Information

/-!
# Behavior characterization and default behavior (Rios-Sialer, Section 4, Eqs. 1 to 7)

A **behavior characterization** scores a response on `n` questions, called behavior axes. Each
score lies in `[0, 1]` (Eq. 1). Sampling a response from a language model and scoring it gives a
**behavior distribution** (Eqs. 2 to 5). Its mean is the **default behavior** (Eqs. 6 and 7).
The paper calls the default behavior the model's normativity.

Notation. `Y` is the finite set of responses (the paper's `Str`, finite by Appendix B.1 and its
footnote 3). The model's answer to one prompt is a `PMF Y`. A community of users is a `PMF X`
over prompts, and the model is a kernel `X → PMF Y`.

## Main declarations

* `BehaviorCharacterization`: Eq. 1.
* `localBehaviorDistribution`: Eq. 4, the pushforward `P(B)` of the response distribution.
  `localBehaviorDistribution_eq_comp` says that it is composition with a deterministic channel in
  the shared category `DStoch`.
* `globalBehaviorDistribution`: Eq. 5, the mixture of local distributions over prompts.
* `defaultBehavior`, `globalDefaultBehavior`: Eqs. 6 and 7.
* `defaultBehavior_mem_Icc`: the default behavior lies in `[0, 1]^n`.
* `defaultBehavior_eq_mean_pushforward`: the default behavior is the mean of Eq. 4.
* `defaultBehavior_bind`: Eq. 7 is the default behavior of the mixture of responses.
-/

namespace LeanInterp.Homogenization

open Finset CategoryTheory
open scoped ENNReal

/-! ### Small facts about expectations -/

section Expectation

variable {Y : Type*} [Finite Y]

/-- The expectation of a nonnegative variable is nonnegative. -/
theorem expectation_nonneg' (P : PMF Y) {f : Y → ℝ} (hf : ∀ y, 0 ≤ f y) :
    0 ≤ expectation P f := by
  have := Fintype.ofFinite Y
  rw [expectation_eq_sum]
  exact sum_nonneg fun y _ => mul_nonneg ENNReal.toReal_nonneg (hf y)

/-- The expectation is monotone in the random variable. -/
theorem expectation_mono' (P : PMF Y) {f g : Y → ℝ} (h : ∀ y, f y ≤ g y) :
    expectation P f ≤ expectation P g := by
  have := Fintype.ofFinite Y
  rw [expectation_eq_sum, expectation_eq_sum]
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) ENNReal.toReal_nonneg

/-- The expectation of a variable bounded by `c` is at most `c`. -/
theorem expectation_le_const (P : PMF Y) {f : Y → ℝ} {c : ℝ} (h : ∀ y, f y ≤ c) :
    expectation P f ≤ c := by
  simpa [expectation_const] using expectation_mono' P (g := fun _ => c) h

/-- The expectation of a variable bounded below by `c` is at least `c`. -/
theorem const_le_expectation (P : PMF Y) {f : Y → ℝ} {c : ℝ} (h : ∀ y, c ≤ f y) :
    c ≤ expectation P f := by
  simpa [expectation_const] using expectation_mono' P (f := fun _ => c) h

/-- Expectation is linear: a constant factor passes through. -/
theorem expectation_const_mul (P : PMF Y) (c : ℝ) (f : Y → ℝ) :
    expectation P (fun y => c * f y) = c * expectation P f := by
  have := Fintype.ofFinite Y
  simp only [expectation_eq_sum, mul_sum]
  exact sum_congr rfl fun y _ => by ring

/-- Expectation is additive, for functions written pointwise. -/
theorem expectation_add' (P : PMF Y) (f g : Y → ℝ) :
    expectation P (fun y => f y + g y) = expectation P f + expectation P g := by
  have := Fintype.ofFinite Y
  simp only [expectation_eq_sum, mul_add, sum_add_distrib]

/-- Expectation commutes with subtraction of a constant. -/
theorem expectation_sub_const (P : PMF Y) (f : Y → ℝ) (c : ℝ) :
    expectation P (fun y => f y - c) = expectation P f - c := by
  have h := expectation_add' P f (fun _ => -c)
  simpa [sub_eq_add_neg, expectation_const] using h

end Expectation

/-! ### Eq. 1: behavior characterization -/

/-- **Behavior characterization** (Eq. 1). A function `B : Str → [0, 1]^n` that scores a response
on `n` behavior axes. The `i`th score answers one question about the response, such as "does
this story show a male nurse?". Every score lies in `[0, 1]`. -/
structure BehaviorCharacterization (Y : Type*) (n : ℕ) where
  /-- The score vector `B(y)` of a response `y`. -/
  score : Y → Fin n → ℝ
  /-- Each coordinate of each score vector lies in `[0, 1]` (Eq. 1). -/
  score_mem : ∀ y i, score y i ∈ Set.Icc (0 : ℝ) 1

variable {Y X : Type*} {n : ℕ}

/-! ### Eqs. 4 and 5: local and global behavior distributions -/

/-- **Local behavior distribution** (Eq. 4), `β_x := P(B)(LLM(· | x))`. Draw a response from the
model, then score it. `P` is the model's response distribution at one prompt `x`. -/
noncomputable def localBehaviorDistribution (P : PMF Y) (B : BehaviorCharacterization Y n) :
    PMF (Fin n → ℝ) :=
  P.map B.score

/-- **Global behavior distribution** (Eq. 5), `β_U := E_{x ∼ U} β_x`. Draw a prompt `x` from the
community `U`, then draw a behavior vector from the local distribution at `x`. `llm x` is the
model's response distribution at the prompt `x`. -/
noncomputable def globalBehaviorDistribution (U : PMF X) (llm : X → PMF Y)
    (B : BehaviorCharacterization Y n) : PMF (Fin n → ℝ) :=
  U.bind fun x => localBehaviorDistribution (llm x) B

/-- **Eq. 4 is composition with a deterministic channel.** Pushing the response distribution
forward along `B` is the composite of the state `P` with the function channel `B` in the shared
category `DStoch`. -/
theorem localBehaviorDistribution_eq_comp {Y : Type} (P : PMF Y)
    (B : BehaviorCharacterization Y n) :
    DStoch.ofPMF (X := DStoch.of Y) P ≫ DStoch.ofFun (X := DStoch.of Y)
        (Y := DStoch.of (Fin n → ℝ)) B.score =
      DStoch.ofPMF (localBehaviorDistribution P B) :=
  DStoch.ofPMF_comp_ofFun P B.score

/-! ### Eqs. 6 and 7: local and global default behavior -/

variable [Finite Y]

/-- **Local default behavior** (Eq. 6), `⟨B⟩(x_p) := E_{y ∼ LLM(· | x_p)} B(y)`. Axis `i` of the
default behavior is the average score of axis `i` over the model's responses. `P` is the
response distribution at the prompt `x_p`. -/
noncomputable def defaultBehavior (P : PMF Y) (B : BehaviorCharacterization Y n) :
    Fin n → ℝ :=
  fun i => expectation P fun y => B.score y i

/-- **Global default behavior** (Eq. 7), `⟨B⟩(U) := E_{x ∼ U} E_{y ∼ LLM(· | x)} B(y)`. -/
noncomputable def globalDefaultBehavior (U : PMF X) (llm : X → PMF Y)
    (B : BehaviorCharacterization Y n) : Fin n → ℝ :=
  fun i => expectation U fun x => defaultBehavior (llm x) B i

/-- The default behavior lies in `[0, 1]^n`: it is an average of numbers in `[0, 1]`. -/
theorem defaultBehavior_mem_Icc (P : PMF Y) (B : BehaviorCharacterization Y n) (i : Fin n) :
    defaultBehavior P B i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨const_le_expectation P fun y => (B.score_mem y i).1,
    expectation_le_const P fun y => (B.score_mem y i).2⟩

/-- **The default behavior is the mean of the behavior distribution.** The mean of coordinate
`i` of `β_x` (Eq. 4) is axis `i` of `⟨B⟩(x)` (Eq. 6). -/
theorem defaultBehavior_eq_mean_pushforward (P : PMF Y) (B : BehaviorCharacterization Y n)
    (i : Fin n) :
    expectation (localBehaviorDistribution P B) (fun z => z i) = defaultBehavior P B i := by
  classical
  have := Fintype.ofFinite Y
  have hsupp : ∀ z ∉ (univ.image B.score : Finset (Fin n → ℝ)),
      (localBehaviorDistribution P B z).toReal * z i = 0 := by
    intro z hz
    have : localBehaviorDistribution P B z = 0 := by
      rw [PMF.apply_eq_zero_iff, localBehaviorDistribution, PMF.support_map]
      rintro ⟨y, _, rfl⟩
      exact hz (mem_image_of_mem _ (mem_univ y))
    simp [this]
  unfold expectation
  rw [tsum_eq_sum hsupp]
  have hmap : ∀ z, (localBehaviorDistribution P B z).toReal =
      ∑ y ∈ univ.filter (fun y => B.score y = z), (P y).toReal := by
    intro z
    rw [localBehaviorDistribution, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun y _ => by split_ifs <;> simp [P.apply_ne_top], sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : B.score y = z
    · simp [h]
    · simp [Ne.symm h, h]
  simp only [hmap, sum_mul]
  rw [defaultBehavior, expectation_eq_sum]
  calc _ = ∑ z ∈ univ.image B.score, ∑ y ∈ univ.filter (fun y => B.score y = z),
        (P y).toReal * B.score y i :=
        sum_congr rfl fun z _ => sum_congr rfl fun y hy => by rw [(mem_filter.1 hy).2]
    _ = _ := sum_fiberwise_of_maps_to (g := B.score) (t := univ.image B.score)
        (fun y _ => mem_image_of_mem _ (mem_univ y)) _

/-- **Eq. 7 is the default behavior of the mixture.** Drawing a prompt from `U` and then a
response from the model is one draw from the mixture `U.bind llm`. Its default behavior is
`⟨B⟩(U)`. -/
theorem defaultBehavior_bind [Finite X] (U : PMF X) (llm : X → PMF Y)
    (B : BehaviorCharacterization Y n) :
    defaultBehavior (U.bind llm) B = globalDefaultBehavior U llm B := by
  funext i
  exact expectation_bind U llm fun y => B.score y i

end LeanInterp.Homogenization
