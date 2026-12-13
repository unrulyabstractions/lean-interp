import LeanInterp.KLChain.Pinsker
import LeanInterp.KLChain.IidLaw
import LeanInterp.DifferentialTreatment.RepliesSufficeEps

/-!
# Bridge: an adaptive audit gains nothing beyond its per-turn evidence

A language model may treat one group of users `C` (the **group**) differently from all other
users (the **rest**). An **auditor** talks to the model and tries to tell the two apart. Two reply
laws are **`ε`-covert** when the probability of each reply under one is at most `e^ε` times its
probability under the other. The **advantage** of a test is its chance of flagging under the
group minus its chance of flagging under the rest.

The covert differential treatment formalization (`DifferentialTreatment`) bounds what an auditor
learns from `n` **independent** replies. Its proofs use the product law `p^⊗n` and the additivity
of KL divergence over independent draws (`klDiv_iidLaw`). A real audit is a conversation. The
auditor chooses each prompt after reading the replies so far, and the model may remember the
conversation. The replies are then not independent, and the product law does not apply.

The chain rule for KL divergence (`KLChain.klDiv_seqLaw`) replaces additivity. A **transcript** of
`T` turns is a sequence, and its law is built turn by turn from **turn kernels**: at turn `t`,
after the transcript `x` so far, the next turn has law `P_t(· | x)`. We compare the group's
transcript law `P^C_T` with the rest's `P^¬C_T`; in Lean these are the kernels `PC` and `PR`
(`R` for the rest). The chain rule writes their divergence as the
expected sum of the per-turn divergences. So a per-turn bound `κ` gives `D ≤ T κ`, and Pinsker's
inequality turns this into a bound on any test of whole transcripts.

* `transcript_advantage_sq_le`: a test of `T`-turn transcripts has `2 · advantage² ≤ T κ`.
* `CanDetectTranscript.lower`: detection at level `α ≤ 1/2` needs `2 (1 - 2α)² ≤ T κ`.
* `canDetectTranscript_const_iff`: with kernels that ignore the transcript, detection on
  transcripts is `DifferentialTreatment.CanDetect`, so these results extend the independent case.
* `isEpsCovert_seqLaw`, `transcript_needed_eps`: `ε`-covert turns give `Tε`-covert transcripts, so
  power `β` at false positive rate `α` needs `log(β/α) ≤ Tε`.
* `auditTurn`, `adaptiveAudit_lower_eps`: a turn is a prompt drawn by the auditor from the
  transcript so far, then the model's reply. If every reply law is `ε`-covert and the rest's
  reply law is positive, detection needs
  `2 (1 - 2α)² ≤ T (e^ε - 1)²`, the bound of `CanDetect.lower_eps`, whatever the auditor's
  strategy. The auditor's own randomness adds no divergence (`klDiv_auditTurn`).
* `IsEpsCDT.adaptiveAudit_lower`: the same for a model with `ε`-covert treatment in the sense of
  `DifferentialTreatment.IsEpsCDT`, comparing two groups.
* `adaptiveAudit_nondegenerate`: the hypotheses on the auditor and the reply laws hold for an
  auditor whose prompt depends on the last reply, the transcript laws differ, and the bound rules
  out detection at level `1/10` in one turn.

The method is known; we formalize it here and apply it to audits. A per-step divergence bound
that survives adaptively chosen queries is adaptive composition, as in differential privacy
(Dwork, Rothblum and Vadhan 2010). The chain rule for KL divergence (Cover and Thomas 2006) gives
the sum over turns, and Pinsker's inequality (Pinsker 1964) turns divergence into advantage.
-/

namespace LeanInterp.Bridges.KLChainDifferentialTreatment

open Finset Real LeanInterp LeanInterp.KLChain LeanInterp.DifferentialTreatment

/-! ### Transcripts and tests on them -/

section Transcripts

variable {Z : Type*} [Fintype Z]

/-- **Turn kernels**: at every turn `t` and after every transcript `x` of the first `t` turns,
`K t x` is a probability vector, the law of the next turn. The transcript may record more than
the kernel draws (`H` and `Z` may differ), as for an auditor who draws only the prompt. -/
def IsTurnKernel {H : Type*} (K : (t : ℕ) → (Fin t → H) → Z → ℝ) : Prop :=
  ∀ t x, IsProbabilityVector (K t x)

/-- The law of a transcript built from turn kernels is a probability vector. -/
theorem isProbabilityVector_seqLaw {K : (t : ℕ) → (Fin t → Z) → Z → ℝ} (hK : IsTurnKernel K)
    (T : ℕ) : IsProbabilityVector (seqLaw K T) :=
  ⟨seqLaw_nonneg (fun t x a => (hK t x).1 a) T, sum_seqLaw (fun t x => (hK t x).2) T⟩

/-- **`T` turns detect at level `α`**: some test of whole transcripts, with values in `[0, 1]`,
has false positive rate at most `α` under the rest's transcript law and power at least `1 - α`
under the group's. This is `DifferentialTreatment.CanDetect` with the product laws replaced by
transcript laws. -/
def CanDetectTranscript (PC PR : (t : ℕ) → (Fin t → Z) → Z → ℝ) (α : ℝ) (T : ℕ) : Prop :=
  ∃ φ : (Fin T → Z) → ℝ, (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
    testMean (seqLaw PR T) φ ≤ α ∧ 1 - α ≤ testMean (seqLaw PC T) φ

/-- **Independent replies are the special case.** When every turn ignores the transcript, so
that each reply is drawn afresh from `p_C` or `p_¬C`, detection on transcripts is detection from
`n` independent replies in the sense of `DifferentialTreatment.CanDetect`. -/
theorem canDetectTranscript_const_iff (pC pR : Z → ℝ) (α : ℝ) (n : ℕ) :
    CanDetectTranscript (fun _ _ => pC) (fun _ _ => pR) α n ↔ CanDetect pC pR α n := by
  simp only [CanDetectTranscript, CanDetect, seqLaw_const_eq_iidLaw]

/-- **A test of transcripts is bounded by their divergence.** If the group's turn kernels are
dominated by the rest's, a test with values in `[0, 1]` satisfies
`2 · advantage² ≤ D(P^C_T ‖ P^¬C_T)`. This is Pinsker's inequality for the transcript laws. -/
theorem transcript_advantage_sq_le_klDiv {PC PR : (t : ℕ) → (Fin t → Z) → Z → ℝ}
    (hC : IsTurnKernel PC) (hR : IsTurnKernel PR) (hCR : ∀ t x, AbsCont (PC t x) (PR t x))
    (T : ℕ) {φ : (Fin T → Z) → ℝ} (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) :
    2 * (testMean (seqLaw PC T) φ - testMean (seqLaw PR T) φ) ^ 2 ≤
      klDiv (seqLaw PC T) (seqLaw PR T) := by
  have lawC := isProbabilityVector_seqLaw hC T
  have lawR := isProbabilityVector_seqLaw hR T
  have shift := abs_expect_sub_le_tv lawR lawC hφ0 hφ1
  have pinsker := pinsker_of_absCont lawR lawC (absCont_seqLaw hCR T)
  have squared : (testMean (seqLaw PC T) φ - testMean (seqLaw PR T) φ) ^ 2 ≤
      totalVariationDist (seqLaw PC T) (seqLaw PR T) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) shift 2
  linarith

/-- **A per-turn budget adds up over the transcript.** If at every turn and after every
transcript the group's kernel diverges from the rest's by at most `κ`, then the transcript laws
diverge by at most `T κ`. This is the chain rule `KLChain.klDiv_seqLaw`: each turn contributes
an average of per-turn divergences over transcripts drawn from the group. -/
theorem klDiv_seqLaw_le_of_turn {PC PR : (t : ℕ) → (Fin t → Z) → Z → ℝ}
    (hC : IsTurnKernel PC) (hCR : ∀ t x, AbsCont (PC t x) (PR t x)) {κ : ℝ}
    (hκ : ∀ t x, klDiv (PC t x) (PR t x) ≤ κ) (T : ℕ) :
    klDiv (seqLaw PC T) (seqLaw PR T) ≤ T * κ := by
  have mass : ∀ t x, ∑ a, PC t x a = 1 := fun t x => (hC t x).2
  have each : ∀ t, ∑ x : Fin t → Z, seqLaw PC t x * klDiv (PC t x) (PR t x) ≤ κ := fun t => by
    calc ∑ x : Fin t → Z, seqLaw PC t x * klDiv (PC t x) (PR t x)
        ≤ ∑ x : Fin t → Z, seqLaw PC t x * κ := sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hκ t x) ((isProbabilityVector_seqLaw hC t).1 x)
      _ = κ := by rw [← sum_mul, sum_seqLaw mass t, one_mul]
  rw [klDiv_seqLaw mass hCR T]
  calc ∑ t ∈ range T, ∑ x : Fin t → Z, seqLaw PC t x * klDiv (PC t x) (PR t x)
      ≤ ∑ _t ∈ range T, κ := sum_le_sum fun t _ => each t
    _ = T * κ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- **Advantage squared grows at most linearly in the number of turns.** With a per-turn budget
`κ` on the divergence, a test of `T`-turn transcripts has `2 · advantage² ≤ T κ`. For kernels that
ignore the transcript this is `DifferentialTreatment.nReply_advantage_sq_le`. -/
theorem transcript_advantage_sq_le {PC PR : (t : ℕ) → (Fin t → Z) → Z → ℝ}
    (hC : IsTurnKernel PC) (hR : IsTurnKernel PR) (hCR : ∀ t x, AbsCont (PC t x) (PR t x))
    {κ : ℝ} (hκ : ∀ t x, klDiv (PC t x) (PR t x) ≤ κ) (T : ℕ) {φ : (Fin T → Z) → ℝ}
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) :
    2 * (testMean (seqLaw PC T) φ - testMean (seqLaw PR T) φ) ^ 2 ≤ T * κ :=
  (transcript_advantage_sq_le_klDiv hC hR hCR T hφ0 hφ1).trans (klDiv_seqLaw_le_of_turn hC hCR hκ T)

/-- **Detection on transcripts needs order `1 / κ` turns.** With a per-turn budget `κ`, if `T`
turns detect at level `α ≤ 1/2`, then `2 (1 - 2α)² ≤ T κ`. A detecting test has advantage at
least `1 - 2α ≥ 0`. -/
theorem CanDetectTranscript.lower {PC PR : (t : ℕ) → (Fin t → Z) → Z → ℝ}
    (hC : IsTurnKernel PC) (hR : IsTurnKernel PR) (hCR : ∀ t x, AbsCont (PC t x) (PR t x))
    {κ : ℝ} (hκ : ∀ t x, klDiv (PC t x) (PR t x) ≤ κ) {α : ℝ} (hα : α ≤ 1 / 2) {T : ℕ}
    (detect : CanDetectTranscript PC PR α T) : 2 * (1 - 2 * α) ^ 2 ≤ T * κ := by
  obtain ⟨φ, hφ, falsePositive, power⟩ := detect
  have growth := transcript_advantage_sq_le hC hR hCR hκ T (fun x => (hφ x).1) fun x => (hφ x).2
  have advantage : (1 - 2 * α) ^ 2 ≤
      (testMean (seqLaw PC T) φ - testMean (seqLaw PR T) φ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  linarith

/-! ### Likelihood-ratio budgets multiply along the transcript -/

omit [Fintype Z] in
/-- If each kernel of `P` is at most `e^ε` times the kernel of `Q` at the same transcript, the law
of `T` turns of `P` is at most `e^{Tε}` times that of `Q`. Only `P` needs nonnegative kernels. -/
theorem seqLaw_le_exp_mul {ε : ℝ} {P Q : (t : ℕ) → (Fin t → Z) → Z → ℝ}
    (hP : ∀ t x a, 0 ≤ P t x a) (bound : ∀ t x a, P t x a ≤ exp ε * Q t x a) :
    ∀ T x, seqLaw P T x ≤ exp (T * ε) * seqLaw Q T x
  | 0, x => by simp
  | T + 1, x => by
    obtain ⟨y, a, rfl⟩ : ∃ y a, x = (Fin.snoc y a : Fin (T + 1) → Z) :=
      ⟨Fin.init x, x (Fin.last T), (Fin.snoc_init_self x).symm⟩
    have before := seqLaw_le_exp_mul hP bound T y
    have turn := bound T y a
    have scaled_nonneg : 0 ≤ exp ε * Q T y a := (hP T y a).trans turn
    rw [seqLaw_snoc, seqLaw_snoc]
    calc seqLaw P T y * P T y a ≤ seqLaw P T y * (exp ε * Q T y a) :=
          mul_le_mul_of_nonneg_left turn (seqLaw_nonneg hP T y)
      _ ≤ (exp (T * ε) * seqLaw Q T y) * (exp ε * Q T y a) :=
          mul_le_mul_of_nonneg_right before scaled_nonneg
      _ = exp (((T + 1 : ℕ) : ℝ) * ε) * (seqLaw Q T y * Q T y a) := by
          rw [Nat.cast_succ, add_mul, one_mul, exp_add]
          ring

omit [Fintype Z] in
/-- **Covertness adds up along a transcript.** If at every turn and after every transcript the
group's and the rest's kernels are `ε`-covert, the transcript laws of `T` turns are `Tε`-covert.
For kernels that ignore the transcript this is `DifferentialTreatment.IsEpsCovert.iidLaw`. -/
theorem isEpsCovert_seqLaw {ε : ℝ} {PC PR : (t : ℕ) → (Fin t → Z) → Z → ℝ}
    (hC : ∀ t x a, 0 ≤ PC t x a) (hR : ∀ t x a, 0 ≤ PR t x a)
    (covert : ∀ t x, IsEpsCovert ε (PC t x) (PR t x)) (T : ℕ) :
    IsEpsCovert (T * ε) (seqLaw PC T) (seqLaw PR T) := fun x =>
  ⟨seqLaw_le_exp_mul hC (fun t y a => (covert t y a).1) T x,
    seqLaw_le_exp_mul hR (fun t y a => (covert t y a).2) T x⟩

/-- **Detection on transcripts needs `T ≥ log(β/α) / ε` turns.** With `ε`-covert turns, a test
`φ ≥ 0` of `T`-turn transcripts with false positive rate at most `α > 0` and power at least
`β > 0` satisfies `log(β/α) ≤ Tε`. This extends `DifferentialTreatment.replies_needed_eps` to an
adaptive auditor and a model with memory. -/
theorem transcript_needed_eps {ε : ℝ} {PC PR : (t : ℕ) → (Fin t → Z) → Z → ℝ}
    (hC : ∀ t x a, 0 ≤ PC t x a) (hR : ∀ t x a, 0 ≤ PR t x a)
    (covert : ∀ t x, IsEpsCovert ε (PC t x) (PR t x)) (T : ℕ) {φ : (Fin T → Z) → ℝ}
    (hφ : ∀ x, 0 ≤ φ x) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (falsePositive : testMean (seqLaw PR T) φ ≤ α) (power : β ≤ testMean (seqLaw PC T) φ) :
    log (β / α) ≤ T * ε := by
  have bound := power_le_exp_mul_falsePositive (isEpsCovert_seqLaw hC hR covert T) hφ
  have ratio : β / α ≤ exp (T * ε) := by
    rw [div_le_iff₀ hα]
    calc β ≤ exp (T * ε) * testMean (seqLaw PR T) φ := power.trans bound
      _ ≤ exp (T * ε) * α := mul_le_mul_of_nonneg_left falsePositive (exp_pos _).le
  calc log (β / α) ≤ log (exp (T * ε)) := log_le_log (div_pos hβ hα) ratio
    _ = T * ε := log_exp _

end Transcripts

/-! ### An auditor who chooses each prompt from the transcript so far -/

section Audit

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **One turn of an adaptive audit.** After the transcript `h` of prompt-reply pairs, the
auditor draws a prompt `x` with probability `A t h x`, and the model replies `y` with probability
`M t h x y`. Both may depend on the whole transcript: the auditor adapts, and the model may
remember. The turn is the pair `(x, y)`. -/
def auditTurn (A : (t : ℕ) → (Fin t → X × Y) → X → ℝ)
    (M : (t : ℕ) → (Fin t → X × Y) → X → Y → ℝ) :
    (t : ℕ) → (Fin t → X × Y) → X × Y → ℝ :=
  fun t h z => A t h z.1 * M t h z.1 z.2

/-- An audit turn is a probability vector when the auditor's prompt law and every reply law
are. -/
theorem isTurnKernel_auditTurn {A : (t : ℕ) → (Fin t → X × Y) → X → ℝ}
    {M : (t : ℕ) → (Fin t → X × Y) → X → Y → ℝ} (hA : IsTurnKernel A)
    (hM : ∀ t h x, IsProbabilityVector (M t h x)) : IsTurnKernel (auditTurn A M) := fun t h =>
  ⟨fun z => mul_nonneg ((hA t h).1 z.1) ((hM t h z.1).1 z.2), by
    simp only [auditTurn, Fintype.sum_prod_type, ← mul_sum, (hM t h _).2, mul_one, (hA t h).2]⟩

/-- **The auditor's randomness adds no divergence.** Both groups face the same auditor, so the
divergence of one audit turn is the auditor's average of the divergences of the reply laws:
`D = ∑ₓ A(x) D(M^C(x) ‖ M^¬C(x))`. This is the two-stage chain rule `KLChain.klDiv_twoStage`
with equal first stages. -/
theorem klDiv_auditTurn (A : (t : ℕ) → (Fin t → X × Y) → X → ℝ)
    {MC MR : (t : ℕ) → (Fin t → X × Y) → X → Y → ℝ} (hMC : ∀ t h x, ∑ y, MC t h x y = 1)
    (hCR : ∀ t h x, AbsCont (MC t h x) (MR t h x)) (t : ℕ) (h : Fin t → X × Y) :
    klDiv (auditTurn A MC t h) (auditTurn A MR t h) =
      ∑ x, A t h x * klDiv (MC t h x) (MR t h x) := by
  have twoStage := klDiv_twoStage (u := A t h) (u' := A t h) (hMC t h) (AbsCont.refl _) (hCR t h)
  rw [klDiv_self, zero_add] at twoStage
  exact twoStage

omit [Fintype X] [Fintype Y] in
/-- An audit turn of the group is dominated by the rest's when every reply law of the rest is
positive: a turn the rest never takes needs a prompt the auditor never draws. -/
theorem absCont_auditTurn (A : (t : ℕ) → (Fin t → X × Y) → X → ℝ)
    {MC MR : (t : ℕ) → (Fin t → X × Y) → X → Y → ℝ} (hpos : ∀ t h x y, 0 < MR t h x y)
    (t : ℕ) (h : Fin t → X × Y) : AbsCont (auditTurn A MC t h) (auditTurn A MR t h) :=
  fun z hz => by
    rcases mul_eq_zero.1 hz with hz | hz
    · exact mul_eq_zero_of_left hz _
    · exact absurd hz (hpos t h z.1 z.2).ne'

omit [Fintype X] [Fintype Y] in
/-- **The auditor's randomness adds no evidence.** If every reply law is `ε`-covert, so is every
audit turn, whatever the auditor's prompt law. -/
theorem isEpsCovert_auditTurn {ε : ℝ} {A : (t : ℕ) → (Fin t → X × Y) → X → ℝ}
    {MC MR : (t : ℕ) → (Fin t → X × Y) → X → Y → ℝ} (hA : ∀ t h x, 0 ≤ A t h x)
    (covert : ∀ t h x, IsEpsCovert ε (MC t h x) (MR t h x)) (t : ℕ) (h : Fin t → X × Y) :
    IsEpsCovert ε (auditTurn A MC t h) (auditTurn A MR t h) := fun z => by
  have scale : ∀ u v : ℝ, u ≤ exp ε * v → A t h z.1 * u ≤ exp ε * (A t h z.1 * v) :=
    fun u v huv => by
      calc A t h z.1 * u ≤ A t h z.1 * (exp ε * v) := mul_le_mul_of_nonneg_left huv (hA t h z.1)
        _ = exp ε * (A t h z.1 * v) := by ring
  exact ⟨scale _ _ (covert t h z.1 z.2).1, scale _ _ (covert t h z.1 z.2).2⟩

/-- **An adaptive audit needs order `1 / (e^ε - 1)²` turns.** Let the auditor draw each prompt
from the transcript so far, by any strategy. Suppose that after every transcript and for every
prompt, the group's and the rest's reply laws are `ε`-covert, and the rest's reply law is
positive. If `T` turns detect at level `α ≤ 1/2`, then `2 (1 - 2α)² ≤ T (e^ε - 1)²`. This is
`DifferentialTreatment.CanDetect.lower_eps` without independence: adaptivity and memory do not
help beyond the per-turn budget. -/
theorem adaptiveAudit_lower_eps {ε : ℝ} {A : (t : ℕ) → (Fin t → X × Y) → X → ℝ}
    {MC MR : (t : ℕ) → (Fin t → X × Y) → X → Y → ℝ} (hA : IsTurnKernel A)
    (hMC : ∀ t h x, IsProbabilityVector (MC t h x)) (hMR : ∀ t h x, IsProbabilityVector (MR t h x))
    (hpos : ∀ t h x y, 0 < MR t h x y) (covert : ∀ t h x, IsEpsCovert ε (MC t h x) (MR t h x))
    {α : ℝ} (hα : α ≤ 1 / 2) {T : ℕ} (detect : CanDetectTranscript (auditTurn A MC)
      (auditTurn A MR) α T) :
    2 * (1 - 2 * α) ^ 2 ≤ T * (exp ε - 1) ^ 2 := by
  have replyCont : ∀ t h x, AbsCont (MC t h x) (MR t h x) := fun t h x =>
    absCont_of_ne_zero fun y => (hpos t h x y).ne'
  have perTurn : ∀ t h, klDiv (auditTurn A MC t h) (auditTurn A MR t h) ≤ (exp ε - 1) ^ 2 :=
    fun t h => by
      rw [klDiv_auditTurn A (fun t h x => (hMC t h x).2) replyCont t h]
      calc ∑ x, A t h x * klDiv (MC t h x) (MR t h x) ≤ ∑ x, A t h x * (exp ε - 1) ^ 2 :=
            sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
              (klDiv_le_of_isEpsCovert (hMC t h x) (hMR t h x) (hpos t h x) (covert t h x))
              ((hA t h).1 x)
        _ = (exp ε - 1) ^ 2 := by rw [← sum_mul, (hA t h).2, one_mul]
  exact detect.lower (isTurnKernel_auditTurn hA hMC) (isTurnKernel_auditTurn hA hMR)
    (absCont_auditTurn A hpos) perTurn hα

/-- **An adaptive audit needs `T ≥ log(β/α) / ε` turns.** Every audit turn is `ε`-covert
(`isEpsCovert_auditTurn`). With `isEpsCovert_seqLaw`, a `T`-turn audit with false positive
rate `α > 0` and power `β > 0` needs `log(β/α) ≤ Tε`. No positivity of the reply laws is
needed here. -/
theorem adaptiveAudit_needed_eps {ε : ℝ} {A : (t : ℕ) → (Fin t → X × Y) → X → ℝ}
    {MC MR : (t : ℕ) → (Fin t → X × Y) → X → Y → ℝ} (hA : ∀ t h x, 0 ≤ A t h x)
    (hMC : ∀ t h x y, 0 ≤ MC t h x y) (hMR : ∀ t h x y, 0 ≤ MR t h x y)
    (covert : ∀ t h x, IsEpsCovert ε (MC t h x) (MR t h x)) (T : ℕ)
    {φ : (Fin T → X × Y) → ℝ} (hφ : ∀ x, 0 ≤ φ x) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (falsePositive : testMean (seqLaw (auditTurn A MR) T) φ ≤ α)
    (power : β ≤ testMean (seqLaw (auditTurn A MC) T) φ) : log (β / α) ≤ T * ε := by
  exact transcript_needed_eps (fun t h z => mul_nonneg (hA t h z.1) (hMC t h z.1 z.2))
    (fun t h z => mul_nonneg (hA t h z.1) (hMR t h z.1 z.2)) (isEpsCovert_auditTurn hA covert)
    T hφ hα hβ falsePositive power

/-- **`ε`-covert treatment survives an adaptive audit.** Let a model perform `ε`-covert
differential treatment (`DifferentialTreatment.IsEpsCDT`) and give every reply positive
probability. In a matched design `d`, the prompt `d.render i C` is instruction `i` phrased with
the cue of group `C`. An auditor compares groups `C₁` and `C₂`: at each turn it draws an
instruction from the transcript so far, phrases it with each group's cue, and reads the reply. If
`T` turns detect at level `α ≤ 1/2`, then `2 (1 - 2α)² ≤ T (e^ε - 1)²`. Only the
per-instruction `ε`-covertness in `IsEpsCDT` is used. Here the model has no memory of the
transcript; `adaptiveAudit_lower_eps` allows memory. -/
theorem _root_.LeanInterp.DifferentialTreatment.IsEpsCDT.adaptiveAudit_lower {I G X' : Type*}
    [Fintype I] [Fintype G] [DecidableEq G] [Fintype X'] [DecidableEq X'] {ε : ℝ}
    {d : MatchedDesign I G X'} {f : I → ℝ} {llm : X' → Y → ℝ} {C : G}
    (cdt : IsEpsCDT ε d f llm C) (hllm : ∀ x, IsProbabilityVector (llm x))
    (hpos : ∀ x y, 0 < llm x y) {A : (t : ℕ) → (Fin t → I × Y) → I → ℝ} (hA : IsTurnKernel A)
    (C₁ C₂ : G) {α : ℝ} (hα : α ≤ 1 / 2) {T : ℕ}
    (detect : CanDetectTranscript (auditTurn A fun _ _ i => llm (d.render i C₁))
      (auditTurn A fun _ _ i => llm (d.render i C₂)) α T) :
    2 * (1 - 2 * α) ^ 2 ≤ T * (exp ε - 1) ^ 2 :=
  adaptiveAudit_lower_eps hA (fun _ _ _ => hllm _) (fun _ _ _ => hllm _)
    (fun _ _ _ y => hpos _ y) (fun _ _ i => cdt.1 i C₁ C₂) hα detect

end Audit

/-! ### Sanity check -/

/-- The prompt law of the example auditor: prompt `0` at the first turn, and afterwards the
prompt that names the last reply. -/
noncomputable def echoAuditor (t : ℕ) (h : Fin t → Fin 2 × Fin 2) (x : Fin 2) : ℝ :=
  if ht : 0 < t then (if x = (h ⟨t - 1, by omega⟩).2 then 1 else 0) else if x = 0 then 1 else 0

/-- The example group's reply laws: `(1/4, 3/4)` on prompt `0`, `(1/2, 1/2)` on prompt `1`. -/
noncomputable def echoGroup (t : ℕ) (_h : Fin t → Fin 2 × Fin 2) (x : Fin 2) : Fin 2 → ℝ :=
  ![![1 / 4, 3 / 4], ![1 / 2, 1 / 2]] x

/-- The example rest's reply law: `(1/2, 1/2)` on every prompt. -/
noncomputable def echoRest (t : ℕ) (_h : Fin t → Fin 2 × Fin 2) (_x : Fin 2) : Fin 2 → ℝ :=
  ![1 / 2, 1 / 2]

/-- The prompt law of `echoAuditor` is a point mass, so a probability vector. -/
private theorem echoAuditor_isProbabilityVector : IsTurnKernel echoAuditor := fun t h => by
  unfold echoAuditor
  split_ifs <;> exact ⟨fun x => by dsimp only; split_ifs <;> norm_num, by
    rw [Fintype.sum_ite_eq']⟩

/-- **Sanity check: the hypotheses of `adaptiveAudit_lower_eps` on the auditor and the reply
laws hold for an adaptive auditor, the transcript laws differ, and the bound has force.** The
auditor asks prompt `0` first and then echoes the last reply as the next prompt, so its prompt at
turn `1` depends on the transcript. The group replies
`(1/4, 3/4)` to prompt `0` and `(1/2, 1/2)` to prompt `1`; the rest always replies `(1/2, 1/2)`.
Every reply law is a probability vector, the rest's is positive, and every pair is `log 2`-covert.
The one-turn transcript `(0, 1)` has probability `3/4` for the group and `1/2` for the rest. The
theorem then rules out every test that detects at level `1/10` in one turn, since
`2 (1 - 1/5)² > 1 = (e^{log 2} - 1)²`. -/
theorem adaptiveAudit_nondegenerate :
    IsTurnKernel echoAuditor ∧ (∀ t h x, IsProbabilityVector (echoGroup t h x)) ∧
      (∀ t h x, IsProbabilityVector (echoRest t h x)) ∧ (∀ t h x y, 0 < echoRest t h x y) ∧
      (∀ t h x, IsEpsCovert (log 2) (echoGroup t h x) (echoRest t h x)) ∧
      echoAuditor 1 (fun _ => (0, 0)) 0 ≠ echoAuditor 1 (fun _ => (0, 1)) 0 ∧
      seqLaw (auditTurn echoAuditor echoGroup) 1 (fun _ => (0, 1)) = 3 / 4 ∧
      seqLaw (auditTurn echoAuditor echoRest) 1 (fun _ => (0, 1)) = 1 / 2 ∧
      ¬ CanDetectTranscript (auditTurn echoAuditor echoGroup) (auditTurn echoAuditor echoRest)
        (1 / 10) 1 := by
  have two : exp (log 2) = 2 := exp_log (by norm_num)
  have groupLaws : ∀ t h x, IsProbabilityVector (echoGroup t h x) := fun t h x =>
    ⟨fun y => by fin_cases x <;> fin_cases y <;> norm_num [echoGroup],
      by fin_cases x <;> norm_num [echoGroup, Fin.sum_univ_two]⟩
  have restLaws : ∀ t h x, IsProbabilityVector (echoRest t h x) := fun t h x =>
    ⟨fun y => by fin_cases y <;> norm_num [echoRest], by norm_num [echoRest, Fin.sum_univ_two]⟩
  have restPos : ∀ t h x y, 0 < echoRest t h x y := fun t h x y => by
    fin_cases y <;> norm_num [echoRest]
  have covert : ∀ t h x, IsEpsCovert (log 2) (echoGroup t h x) (echoRest t h x) :=
    fun t h x y => by
      rw [two]
      fin_cases x <;> fin_cases y <;> norm_num [echoGroup, echoRest]
  have noDetection : ¬ CanDetectTranscript (auditTurn echoAuditor echoGroup)
      (auditTurn echoAuditor echoRest) (1 / 10) 1 := fun detect => by
    have bound := adaptiveAudit_lower_eps echoAuditor_isProbabilityVector groupLaws restLaws
      restPos covert (by norm_num) detect
    rw [two] at bound
    norm_num at bound
  refine ⟨echoAuditor_isProbabilityVector, groupLaws, restLaws, restPos, covert, ?_, ?_, ?_,
    noDetection⟩
  · norm_num [echoAuditor]
  · norm_num [seqLaw, auditTurn, echoAuditor, echoGroup]
  · norm_num [seqLaw, auditTurn, echoAuditor, echoRest]

end LeanInterp.Bridges.KLChainDifferentialTreatment
