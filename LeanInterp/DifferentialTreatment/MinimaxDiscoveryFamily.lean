import LeanInterp.DifferentialTreatment.DiscoveryInvariance
import LeanInterp.DifferentialTreatment.MinimaxDiscoveryReduction

/-!
# Replies needed to search over many characterizations (our addition)

`MinimaxDiscoveryReduction.lean` bounds the replies in terms of the number of groups. Here the group
is fixed, and Eq. 1 searches a set `H` of characterizations. We give a set `H` of any size for which
the replies needed grow with `log |H|`.

**The instance.** A reply answers a list `Q` of yes/no questions at once, so it is a vector of bits,
one for each question. Under the law of the rest, every bit has the law `b`, independently. Under
the law of the group, one unknown question `j` has the law `a ≠ b` instead, and nothing else
changes. The set `H` holds one characterization for each question (`question`). Total variation
under question `i` is then `|a(1) - b(1)|` for `i = j` and `0` otherwise, so question `j` is the
only solution of Eq. 1 (`isDiscoveryOptimum_question_iff`).

**The result** (`findsBestQuestion_iff_canName`). A procedure that finds the solution from `n`
replies of the group, at error `δ`, is a rule that names one treated group among `|H|` groups from
`n` replies per group. The bits of the questions play the part of the groups. So every bound for
naming transfers. With `Δ = TV(a, b)`:

* `n D(a ‖ b) ≥ (1 - δ) log |H| - log 2` is necessary (`FindsBestQuestion.fano`).
* `n Δ² ≥ 2 log (|H| / δ)` is enough (`findsBestQuestion_of_le`).

So the term `log |H|` in the bounds of `UniformDiscovery.lean` and `ConsistentDiscoveryRate.lean`
cannot be removed in general. The auditor of this file knows `a` and `b`, so the lower bound also
holds without that knowledge. A particular `H` can need fewer replies, for example when its members
are strongly related.

**What stays open.** The upper bounds for total variation also need `n` to grow linearly with the
number `m` of score vectors. We state a lower bound of order `√m` as a named open statement
(`SupportSizeLowerBound`).

## Main declarations

* `question`, `questionLaw`, `lawTV_question`, `isDiscoveryOptimum_question_iff`.
* `FindsBestQuestion`, `findsBestQuestion_iff_canName`, `FindsBestQuestion.fano`,
  `findsBestQuestion_of_le`.
* `questions_nondegenerate`: `1024` questions.
* `SupportSizeLowerBound`: open here.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {a b : Fin 2 → ℝ} {δ : ℝ} {n : ℕ}

/-! ### The instance -/

/-- **Question `i`** as a characterization with one axis: the score is the bit that answers it. -/
def question {Q : Type*} (i : Q) : Characterization (Q → Fin 2) 1 where
  score y _ := if y i = 1 then 1 else 0
  score_mem y _ := by split_ifs <;> norm_num

/-- The **reply law of the group** when question `j` is the one that changed: the bits are
independent, bit `j` has the law `a`, and every other bit has the law `b`. -/
def questionLaw (a b : Fin 2 → ℝ) (j : Q) : (Q → Fin 2) → ℝ := cellLaw (armLaw a b j)

/-- The rate of question `i` under independent bits is the chance that bit `i` is one. -/
theorem axisMean_question {P : Q → Fin 2 → ℝ} (hP : ∀ i, IsProbabilityVector (P i)) (i : Q) :
    axisMean (question i) (cellLaw P) 0 = P i 1 := by
  have marginal := sum_cellLaw_mul_apply (fun k => (hP k).2) i
    fun y : Fin 2 => if y = 1 then (1 : ℝ) else 0
  simp only [axisMean, question]
  rw [marginal]
  simp

/-- **What question `i` sees.** The total variation between the group and the rest is
`|a(1) - b(1)|` under the changed question and `0` under every other one. -/
theorem lawTV_question (ha : IsProbabilityVector a) (hb : IsProbabilityVector b) (i j : Q) :
    lawTV (behaviorLaw (question i) (questionLaw a b j))
        (behaviorLaw (question i) (cellLaw fun _ => b)) = if i = j then |a 1 - b 1| else 0 := by
  have arm := armLaw_isProbabilityVector ha hb j
  rw [questionLaw, lawTV_eq_abs_gap_of_binary
      (fun y => by by_cases h : y i = 1 <;> simp [question, h])
      ((cellLaw_isProbabilityVector arm).2.trans
        (cellLaw_isProbabilityVector fun _ => hb).2.symm),
    axisMean_question arm, axisMean_question fun _ => hb, armLaw]
  split_ifs <;> simp

/-- **The changed question is the only solution of Eq. 1** over the set of all questions. -/
theorem isDiscoveryOptimum_question_iff (ha : IsProbabilityVector a) (hb : IsProbabilityVector b)
    (differ : a 1 ≠ b 1) (i j : Q) :
    IsDiscoveryOptimum lawTV (questionLaw a b j) (cellLaw fun _ => b) (Set.range question)
      (question i) ↔ i = j := by
  simp only [IsDiscoveryOptimum, discoveryObjective, Set.mem_range_self, true_and,
    Set.forall_mem_range, lawTV_question ha hb]
  constructor
  · intro best
    by_contra ne
    have := best j
    rw [ite_eq_left rfl, ite_eq_right ne] at this
    exact this.not_gt (abs_pos.2 (sub_ne_zero.2 differ))
  · rintro rfl i'
    rw [ite_eq_left rfl]
    split_ifs
    exacts [le_rfl, abs_nonneg _]

/-! ### Finding the question is naming a group -/

/-- **`n` replies of the group find the best question at error `δ`.** Some procedure returns a
question that solves Eq. 1 with probability at least `1 - δ`, whichever question changed. The law of
the rest is known, so replies from the rest would add nothing. -/
def FindsBestQuestion (Q : Type*) [Fintype Q] [DecidableEq Q] (a b : Fin 2 → ℝ) (δ : ℝ) (n : ℕ) :
    Prop :=
  ∃ ψ : (Fin n → Q → Fin 2) → Q → ℝ, IsDecisionRule ψ ∧
    ∀ j, 1 - δ ≤ successProb (iidLaw (questionLaw a b j) n) ψ fun i =>
      IsDiscoveryOptimum lawTV (questionLaw a b j) (cellLaw fun _ => b) (Set.range question)
        (question i)

/-- `n` replies with one bit per question hold the same data as `n` bits per question. -/
theorem testMean_questionLaw (j : Q) (g : (Fin n → Q → Fin 2) → ℝ) :
    testMean (iidLaw (questionLaw a b j) n) g =
      testMean (namingLaw a b n j) fun D => g fun k i => D i k := by
  rw [testMean, testMean, ← (Equiv.piComm fun (_ : Q) (_ : Fin n) => Fin 2).sum_comp]
  refine sum_congr rfl fun D _ => ?_
  have weight : iidLaw (questionLaw a b j) n (fun k i => D i k) = namingLaw a b n j D := by
    simp only [iidLaw, questionLaw, cellLaw, namingLaw]
    exact prod_comm
  exact congrArg (· * _) weight

/-- **Searching the questions is naming one of `|Q|` groups.** For two laws of a bit with
`a(1) ≠ b(1)`, `n` replies find the best question at error `δ` exactly when `n` replies per group
name one treated group among `|Q|` at error `δ`. -/
theorem findsBestQuestion_iff_canName (ha : IsProbabilityVector a) (hb : IsProbabilityVector b)
    (differ : a 1 ≠ b 1) : FindsBestQuestion Q a b δ n ↔ CanName Q a b δ n := by
  have success : ∀ (ψ : (Fin n → Q → Fin 2) → Q → ℝ) (j : Q),
      successProb (iidLaw (questionLaw a b j) n) ψ (fun i =>
        IsDiscoveryOptimum lawTV (questionLaw a b j) (cellLaw fun _ => b) (Set.range question)
          (question i)) = 1 - errorProb (namingLaw a b n) (fun D => ψ fun k i => D i k) j :=
    fun ψ j => by
      simp only [isDiscoveryOptimum_question_iff ha hb differ, successProb, filter_eq', mem_univ,
        ite_true, sum_singleton, errorProb, sub_sub_cancel]
      exact testMean_questionLaw j fun D => ψ D j
  constructor
  · rintro ⟨ψ, hψ, good⟩
    refine ⟨fun D => ψ fun k i => D i k, fun D => hψ _, fun j => ?_⟩
    linarith [good j, success ψ j]
  · rintro ⟨ψ, hψ, small⟩
    refine ⟨fun D => ψ fun i k => D k i, fun D => hψ _, fun j => ?_⟩
    rw [success]
    linarith [small j]

/-- **The replies needed grow with `log |H|`.** Let `b` be positive and let there be two or more
questions. If `n` replies find the best question at error `δ`, then
`n D(a ‖ b) ≥ (1 - δ) log |Q| - log 2`. The set `H` has `|Q|` members. -/
theorem FindsBestQuestion.fano (two : 2 ≤ Fintype.card Q) (ha : IsProbabilityVector a)
    (hb : IsProbabilityVector b) (hbos : ∀ y, 0 < b y) (differ : a 1 ≠ b 1)
    (finds : FindsBestQuestion Q a b δ n) :
    (1 - δ) * Real.log (Fintype.card Q) - Real.log 2 ≤ n * klDiv a b :=
  ((findsBestQuestion_iff_canName ha hb differ).1 finds).fano two ha hb hbos

/-- **Order `log |H| / Δ²` replies are enough** for this set: `2 log (|Q| / δ) ≤ n TV(a, b)²`. -/
theorem findsBestQuestion_of_le [Nonempty Q] (ha : IsProbabilityVector a)
    (hb : IsProbabilityVector b) (differ : a 1 ≠ b 1) (hδ : 0 < δ)
    (enough : 2 * Real.log (Fintype.card Q / δ) ≤ n * totalVariationDist a b ^ 2) :
    FindsBestQuestion Q a b δ n :=
  (findsBestQuestion_iff_canName ha hb differ).2 (canName_of_le ha hb hδ enough)

/-! ### Explicit numbers and an open statement -/

/-- **Sanity check.** With `1024` questions, a changed bit of law `(1/4, 3/4)` and other bits of law
`(1/2, 1/2)`, some number of replies finds the changed question at error `1/10`, and at least `43`
are needed. -/
theorem questions_nondegenerate :
    (∃ n, FindsBestQuestion (Fin 1024) skewLaw evenLaw (1 / 10) n) ∧
      ∀ n, FindsBestQuestion (Fin 1024) skewLaw evenLaw (1 / 10) n → 43 ≤ n := by
  obtain ⟨probS, probE, -, differ, -, few⟩ := fano_nondegenerate
  have bit : skewLaw 1 ≠ evenLaw 1 := by norm_num [skewLaw, evenLaw]
  have same := fun n => findsBestQuestion_iff_canName (Q := Fin 1024) (δ := 1 / 10) (n := n)
    probS probE bit
  exact ⟨⟨_, (same _).2 (canName_minNamingReplies probS probE differ (by norm_num))⟩,
    fun n finds => few n ((same n).1 finds)⟩

/-- **Stated, open here: a lower bound in the number of possible replies.** Three groups give `n`
replies each, out of `m ≥ 2` possible replies. One group has the law `p` and the other two have `q`.
Suppose one rule names the treated group with error at most `1/10` for *every* pair of laws at total
variation at least `1/4`. Then `n ≥ c √m`, for one constant `c > 0`. A rule that knows `p` and `q`
needs no such term. The statement is of the kind known for testing whether two samples have the same
law, where a sample smaller than order `√m` shows no repeated reply. With a one-to-one
characterization the number of score vectors is `m`, so the statement would show that some growth in
the number of score vectors is needed. -/
def SupportSizeLowerBound : Prop :=
  ∃ c > (0 : ℝ), ∀ m n : ℕ, 2 ≤ m →
    (∃ ψ : (Fin 3 → Fin n → Fin m) → Fin 3 → ℝ, IsDecisionRule ψ ∧
      ∀ p q : Fin m → ℝ, IsProbabilityVector p → IsProbabilityVector q →
        1 / 4 ≤ totalVariationDist p q → ∀ k, errorProb (namingLaw p q n) ψ k ≤ 1 / 10) →
    c * √m ≤ n

end LeanInterp.DifferentialTreatment
