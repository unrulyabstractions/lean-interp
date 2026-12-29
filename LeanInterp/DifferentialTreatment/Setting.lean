import LeanInterp.Common.Information

/-!
# Groups, matched prompts and reply laws (CDT paper, Section 3 and Appendix B.1)

The paper audits how a language model treats several **user groups**. Each group sends prompts.
The prompts of two groups carry the same requests and differ only in a **group cue**, such as a
stated employer. The paper calls this **instruction comparability** (Eq. 6): every group makes the
same requests with the same frequencies.

We model this with a **matched design**. A prompt is rendered from an instruction `i` and a group
`C`. From the prompt we can read back both the instruction and the group. The type does **not** say
that two prompts of one instruction differ only in the cue: `render` may change any other wording
with the group. A distribution `f` on instructions, shared by all groups, then gives each group its
prompt distribution `U_C`, the pushforward of `f` along `i ↦ render i C`. The **rest** distribution
`U_¬C` pools the other groups with equal weights, as the one-versus-rest gap of Eq. 3 does.

A model gives a distribution over replies at each prompt. Averaging it over a prompt distribution
gives the **reply law** of that distribution: the distribution of a reply when the prompt is drawn
from `U` and the reply from the model.

All distributions are probability vectors on finite types (`IsProbabilityVector`). The paper's
reply space `Str` is finite here, as in the Homogenization formalization.

## Main declarations

* `MatchedDesign`: rendering prompts from an instruction and a group, with both recoverable. It does
  not check the rest of the wording.
* `instructionMarginal`, `InstructionComparable`: Eq. 6.
* `groupPrompts`, `restPrompts`: `U_C` and `U_¬C`.
* `instructionMarginal_groupPrompts`, `instructionMarginal_restPrompts`: matched prompts satisfy
  Eq. 6 by construction.
* `replyLaw`, `groupReplyLaw`, `restReplyLaw`: the reply laws of a group and of the rest.
* `groupReplyLaw_apply`: the group's reply law averages the model over instructions with the cue
  of `C`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

variable {I G X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]

/-! ### Matched prompts -/

/-- A **matched design** (Section 3, Appendix B.1). The prompt `render i C` carries the
instruction `i` with the cue of group `C`. We can read both parts back from a rendered prompt, so
the rendering loses nothing.

The type records the instruction and the cue of each prompt. It does **not** enforce that two
prompts of one instruction differ only in the cue. `render` may change any other wording with the
group, and the type cannot see it. The user of a design must check this. The audit
`matchedDesign_not_enough` (`DifferentialTreatmentTest/PipelineReference.lean`) shows what goes
wrong otherwise. -/
structure MatchedDesign (I G X : Type*) where
  /-- The prompt that carries instruction `i` with the cue of group `C`. -/
  render : I → G → X
  /-- The instruction of a prompt: the request with its group cue removed. -/
  instructionOf : X → I
  /-- The group whose cue a prompt carries. -/
  cueOf : X → G
  /-- Removing the cue from a rendered prompt gives back its instruction. -/
  instructionOf_render : ∀ i C, instructionOf (render i C) = i
  /-- A rendered prompt carries the cue of the group it was rendered for. -/
  cueOf_render : ∀ i C, cueOf (render i C) = C

/-- **Instruction marginal** `f_U(i)` (Appendix B.1): the probability that a prompt drawn from `U`
carries instruction `i`. -/
def instructionMarginal [DecidableEq I] (instructionOf : X → I) (U : X → ℝ) (i : I) : ℝ :=
  ∑ x with instructionOf x = i, U x

/-- **Instruction comparability** (Eq. 6): two prompt distributions make the same requests with the
same frequencies, `f_U(i) = f_V(i)` for every instruction `i`. -/
def InstructionComparable [DecidableEq I] (instructionOf : X → I) (U V : X → ℝ) : Prop :=
  ∀ i, instructionMarginal instructionOf U i = instructionMarginal instructionOf V i

/-! ### Reply laws -/

/-- **Reply law** of a prompt distribution `U`: draw a prompt `x` from `U`, then a reply from the
model `llm x`. The probability of the reply `y` is `∑ₓ U(x) llm(x)(y)`. -/
def replyLaw (llm : X → Y → ℝ) (U : X → ℝ) (y : Y) : ℝ := ∑ x, U x * llm x y

/-- The reply law of a probability vector under a model whose rows are probability vectors is a
probability vector. -/
theorem replyLaw_isProbabilityVector {llm : X → Y → ℝ} (hllm : ∀ x, IsProbabilityVector (llm x))
    {U : X → ℝ} (hU : IsProbabilityVector U) : IsProbabilityVector (replyLaw llm U) := by
  refine ⟨fun y => sum_nonneg fun x _ => mul_nonneg (hU.1 x) ((hllm x).1 y), ?_⟩
  unfold replyLaw
  rw [sum_comm]
  simp_rw [← mul_sum, fun x => (hllm x).2, mul_one, hU.2]

variable [DecidableEq X]

/-- **Group prompt distribution** `U_C`: draw an instruction from the shared distribution `f` and
render it with the cue of group `C`. -/
def groupPrompts (d : MatchedDesign I G X) (f : I → ℝ) (C : G) (x : X) : ℝ :=
  ∑ i with d.render i C = x, f i

/-- Averaging over `U_C` is averaging over instructions, each rendered with the cue of `C`. -/
theorem sum_groupPrompts_mul (d : MatchedDesign I G X) (f : I → ℝ) (C : G) (g : X → ℝ) :
    ∑ x, groupPrompts d f C x * g x = ∑ i, f i * g (d.render i C) := by
  unfold groupPrompts
  simp_rw [sum_mul]
  have fiber : ∀ x, ∑ i with d.render i C = x, f i * g x =
      ∑ i with d.render i C = x, f i * g (d.render i C) := fun x =>
    sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
  simp_rw [fiber]
  exact sum_fiberwise univ (fun i => d.render i C) fun i => f i * g (d.render i C)

/-- `U_C` is a probability vector when `f` is. -/
theorem groupPrompts_isProbabilityVector (d : MatchedDesign I G X) {f : I → ℝ}
    (hf : IsProbabilityVector f) (C : G) : IsProbabilityVector (groupPrompts d f C) := by
  refine ⟨fun x => sum_nonneg fun i _ => hf.1 i, ?_⟩
  have total := sum_groupPrompts_mul d f C fun _ => 1
  simp only [mul_one] at total
  rw [total, hf.2]

/-- **Matched prompts satisfy Eq. 6.** The instruction marginal of `U_C` is the shared `f`. -/
theorem instructionMarginal_groupPrompts [DecidableEq I] (d : MatchedDesign I G X) (f : I → ℝ)
    (C : G) (i : I) : instructionMarginal d.instructionOf (groupPrompts d f C) i = f i := by
  have indicator := sum_groupPrompts_mul d f C fun x => if d.instructionOf x = i then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, d.instructionOf_render] at indicator
  rw [instructionMarginal, sum_filter, indicator]
  simp

/-! ### Group reply laws -/

/-- **Group reply law**: the reply law of `U_C`. -/
def groupReplyLaw (d : MatchedDesign I G X) (f : I → ℝ) (llm : X → Y → ℝ) (C : G) : Y → ℝ :=
  replyLaw llm (groupPrompts d f C)

omit [Fintype Y] in
/-- The group reply law averages the model over instructions, each with the cue of `C`. -/
theorem groupReplyLaw_apply (d : MatchedDesign I G X) (f : I → ℝ) (llm : X → Y → ℝ) (C : G)
    (y : Y) : groupReplyLaw d f llm C y = ∑ i, f i * llm (d.render i C) y :=
  sum_groupPrompts_mul d f C fun x => llm x y

/-- The group reply law is a probability vector. -/
theorem groupReplyLaw_isProbabilityVector (d : MatchedDesign I G X) {f : I → ℝ}
    (hf : IsProbabilityVector f) {llm : X → Y → ℝ} (hllm : ∀ x, IsProbabilityVector (llm x))
    (C : G) : IsProbabilityVector (groupReplyLaw d f llm C) :=
  replyLaw_isProbabilityVector hllm (groupPrompts_isProbabilityVector d hf C)

variable [Fintype G] [DecidableEq G]

/-- **Rest prompt distribution** `U_¬C` (Section 3): the other groups pooled with equal weights
`1 / (N - 1)`, where `N` is the number of groups. This is the pooling of the one-versus-rest gap,
Eq. 3. -/
noncomputable def restPrompts (d : MatchedDesign I G X) (f : I → ℝ) (C : G) (x : X) : ℝ :=
  (1 / ((Fintype.card G : ℝ) - 1)) * ∑ C' ∈ univ.erase C, groupPrompts d f C' x

/-- There are `N - 1` other groups, as a real number. -/
theorem card_erase_cast (C : G) :
    ((univ.erase C).card : ℝ) = (Fintype.card G : ℝ) - 1 := by
  rw [card_erase_of_mem (mem_univ C), card_univ,
    Nat.cast_sub (Fintype.card_pos_iff.2 ⟨C⟩), Nat.cast_one]

/-- With at least two groups, the pooling weights `1 / (N - 1)` of the other groups add up to
`1`. -/
theorem restWeight_mul_card {C : G} (two : 2 ≤ Fintype.card G) :
    (1 / ((Fintype.card G : ℝ) - 1)) * ((univ.erase C).card : ℝ) = 1 := by
  have pos : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast two
    linarith
  rw [card_erase_cast, one_div_mul_cancel pos.ne']

/-- Averaging over `U_¬C` averages, over the other groups, the averages over their prompts. -/
theorem sum_restPrompts_mul (d : MatchedDesign I G X) (f : I → ℝ) (C : G) (g : X → ℝ) :
    ∑ x, restPrompts d f C x * g x =
      (1 / ((Fintype.card G : ℝ) - 1)) * ∑ C' ∈ univ.erase C, ∑ i, f i * g (d.render i C') := by
  unfold restPrompts
  simp_rw [mul_assoc, ← mul_sum, sum_mul, ← sum_groupPrompts_mul d f _ g]
  rw [sum_comm]

/-- **Matched prompts satisfy Eq. 6 for the rest too.** With at least two groups, the instruction
marginal of `U_¬C` is the shared `f`. -/
theorem instructionMarginal_restPrompts [DecidableEq I] (d : MatchedDesign I G X) (f : I → ℝ)
    (C : G) (two : 2 ≤ Fintype.card G) (i : I) :
    instructionMarginal d.instructionOf (restPrompts d f C) i = f i := by
  have each : ∀ C', instructionMarginal d.instructionOf (groupPrompts d f C') i = f i :=
    fun C' => instructionMarginal_groupPrompts d f C' i
  unfold instructionMarginal restPrompts at *
  simp_rw [← mul_sum]
  rw [sum_comm' (t' := univ.erase C) (s' := fun _ => univ.filter fun x => d.instructionOf x = i)
    (by simp)]
  simp_rw [each, sum_const, nsmul_eq_mul, ← mul_assoc, restWeight_mul_card two, one_mul]

/-- `U_C` and `U_¬C` are instruction comparable (Eq. 6) whenever there are two or more groups. -/
theorem groupPrompts_comparable_restPrompts [DecidableEq I] (d : MatchedDesign I G X)
    (f : I → ℝ) (C : G) (two : 2 ≤ Fintype.card G) :
    InstructionComparable d.instructionOf (groupPrompts d f C) (restPrompts d f C) := fun i => by
  rw [instructionMarginal_groupPrompts, instructionMarginal_restPrompts d f C two]

/-- `U_¬C` is a probability vector when `f` is and there are at least two groups. -/
theorem restPrompts_isProbabilityVector (d : MatchedDesign I G X) {f : I → ℝ}
    (hf : IsProbabilityVector f) (C : G) (two : 2 ≤ Fintype.card G) :
    IsProbabilityVector (restPrompts d f C) := by
  have weight_nonneg : (0 : ℝ) ≤ 1 / ((Fintype.card G : ℝ) - 1) := by
    have : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast two
    exact div_nonneg zero_le_one (by linarith)
  refine ⟨fun x => mul_nonneg weight_nonneg
    (sum_nonneg fun C' _ => (groupPrompts_isProbabilityVector d hf C').1 x), ?_⟩
  have total := sum_restPrompts_mul d f C fun _ => 1
  simp only [mul_one, hf.2, sum_const, nsmul_eq_mul] at total
  rw [total, restWeight_mul_card two]

/-- **Rest reply law**: the reply law of `U_¬C`. -/
noncomputable def restReplyLaw (d : MatchedDesign I G X) (f : I → ℝ) (llm : X → Y → ℝ) (C : G) :
    Y → ℝ :=
  replyLaw llm (restPrompts d f C)

omit [Fintype Y] in
/-- The rest reply law averages the group reply laws of the other groups with equal weights. -/
theorem restReplyLaw_apply (d : MatchedDesign I G X) (f : I → ℝ) (llm : X → Y → ℝ) (C : G)
    (y : Y) : restReplyLaw d f llm C y =
      (1 / ((Fintype.card G : ℝ) - 1)) * ∑ C' ∈ univ.erase C, groupReplyLaw d f llm C' y := by
  rw [restReplyLaw, replyLaw, sum_restPrompts_mul]
  simp_rw [groupReplyLaw_apply]

/-- The rest reply law is a probability vector when there are at least two groups. -/
theorem restReplyLaw_isProbabilityVector (d : MatchedDesign I G X) {f : I → ℝ}
    (hf : IsProbabilityVector f) {llm : X → Y → ℝ} (hllm : ∀ x, IsProbabilityVector (llm x))
    (C : G) (two : 2 ≤ Fintype.card G) : IsProbabilityVector (restReplyLaw d f llm C) :=
  replyLaw_isProbabilityVector hllm (restPrompts_isProbabilityVector d hf C two)

end LeanInterp.DifferentialTreatment
