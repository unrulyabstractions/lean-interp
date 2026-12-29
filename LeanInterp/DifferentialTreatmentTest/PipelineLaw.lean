import LeanInterp.DifferentialTreatmentTest.NoiseRobustnessAxes

/-!
# Probability tools for a test that runs in stages (current draft, Section 4)

An audit is a chain of random stages. The helpers first choose the groups and the questions. The
two models then answer. A judge scores the answers. Shuffles give the p-value. The later stages
depend on the earlier ones: which prompts are sent depends on which groups were kept.

This file gives the small amount of probability that such a chain needs.

* **Stages.** `FinDist.compose P κ` draws `a` from `P` and then `b` from `κ a`. Independent stages
  are the case where `κ` is constant.
* **Independent coordinates.** `FinDist.pi` draws each coordinate of a tuple from its own law.
  `gridLaw` does the same for every cell of an array.
* **Conditioning.** `FinDist.cond P E` is the law `P` given the event `E`. A bound that holds given
  every value of a quantity holds without conditioning (`FinDist.expect_le_of_cond_le`,
  `FinDist.probOf_le_of_cond_le`).
* **Exchangeable given side information.** `LawInvariantGiven` says that relabelling the data does
  not change its joint law with some side information `s`. Here `s` is what the helpers knew. We
  then condition on anything that relabelling does not change, and the data stays exchangeable
  (`LawInvariantGiven.cond_map`). This is the step that makes a test valid **given the chosen
  groups and questions**.
* **Shuffles as data.** `mcRejectProb` averages over the random shuffles. We rewrite it as a
  probability under the uniform law on shuffles (`mcRejectProb_eq_probOf`).

These are textbook facts, stated for the finite distributions `FinDist` of this folder.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset

/-! ### Stages, independent coordinates and conditioning -/

namespace FinDist

variable {A B Ω : Type*} [Fintype A] [Fintype B] [Fintype Ω]

/-- **Two stages in a row.** Draw `a` from `P`, then draw `b` from `κ a`. -/
def compose (P : FinDist A) (κ : A → FinDist B) : FinDist (A × B) where
  prob x := P.prob x.1 * (κ x.1).prob x.2
  nonneg x := mul_nonneg (P.nonneg _) ((κ _).nonneg _)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, (κ _).sum_eq_one, mul_one, P.sum_eq_one]

/-- The expectation over two stages is the expectation, over the first, of the expectation over
the second. -/
theorem expect_compose (P : FinDist A) (κ : A → FinDist B) (h : A × B → ℝ) :
    (P.compose κ).expect h = P.expect fun a => (κ a).expect fun b => h (a, b) := by
  simp only [expect, compose, Fintype.sum_prod_type, mul_sum, mul_assoc]

/-- **Independent coordinates.** Draw each coordinate `k` of a tuple from its own law `μ k`. -/
def pi {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → FinDist B) : FinDist (ι → B) where
  prob y := ∏ k, (μ k).prob (y k)
  nonneg _ := prod_nonneg fun _ _ => (μ _).nonneg _
  sum_eq_one := by
    rw [← Fintype.prod_sum fun k b => (μ k).prob b]
    simp only [(μ _).sum_eq_one, prod_const_one]

/-- The indicator of an event is nonnegative. -/
theorem indicator_nonneg (p : Prop) [Decidable p] : (0 : ℝ) ≤ if p then 1 else 0 := by
  split_ifs <;> norm_num

/-- A probability is nonnegative. -/
theorem probOf_nonneg (P : FinDist Ω) (E : Ω → Prop) [DecidablePred E] : 0 ≤ P.probOf E :=
  sum_nonneg fun ω _ => mul_nonneg (P.nonneg ω) (indicator_nonneg (E ω))

/-- An event that contains an outcome of positive probability has positive probability. -/
theorem probOf_pos (P : FinDist Ω) {E : Ω → Prop} [DecidablePred E] {ω : Ω} (hω : 0 < P.prob ω)
    (hE : E ω) : 0 < P.probOf E := by
  refine sum_pos' (fun ω' _ => mul_nonneg (P.nonneg ω') (indicator_nonneg (E ω')))
    ⟨ω, mem_univ ω, ?_⟩
  simpa only [hE, ↓reduceIte, mul_one] using hω

/-- An outcome in an event of probability zero has probability zero. -/
theorem prob_eq_zero_of_probOf_eq_zero (P : FinDist Ω) {E : Ω → Prop} [DecidablePred E]
    (h0 : P.probOf E = 0) {ω : Ω} (hE : E ω) : P.prob ω = 0 :=
  le_antisymm (not_lt.1 fun hω => (P.probOf_pos hω hE).ne' h0) (P.nonneg ω)

/-- **The law `P` given the event `E`.** Outcomes outside `E` get weight zero, and the rest is
rescaled. The event must have positive probability. -/
noncomputable def cond (P : FinDist Ω) (E : Ω → Prop) [DecidablePred E] (hE : 0 < P.probOf E) :
    FinDist Ω where
  prob ω := P.prob ω * (if E ω then 1 else 0) / P.probOf E
  nonneg ω := div_nonneg (mul_nonneg (P.nonneg ω) (indicator_nonneg (E ω))) hE.le
  sum_eq_one := by
    rw [← sum_div]
    exact div_self hE.ne'

/-- The expectation given `E` is the expectation on `E`, divided by the probability of `E`. -/
theorem expect_cond (P : FinDist Ω) (E : Ω → Prop) [DecidablePred E] (hE : 0 < P.probOf E)
    (h : Ω → ℝ) :
    (P.cond E hE).expect h = P.expect (fun ω => if E ω then h ω else 0) / P.probOf E := by
  simp only [expect, cond, sum_div]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs <;> ring

/-- **A bound given every value of `D` is a bound.** If the expectation of `h` given `D = d` is at
most `a` for every value `d` that can occur, then the expectation of `h` is at most `a`. -/
theorem expect_le_of_cond_le {δ : Type*} [DecidableEq δ] (P : FinDist Ω) (D : Ω → δ) (h : Ω → ℝ)
    {a : ℝ} (bound : ∀ d (hd : 0 < P.probOf fun ω => D ω = d),
      (P.cond (fun ω => D ω = d) hd).expect h ≤ a) :
    P.expect h ≤ a := by
  -- Split every expectation by the value of `D`.
  have split : ∀ f : Ω → ℝ, P.expect f =
      ∑ d ∈ univ.image D, P.expect fun ω => if D ω = d then f ω else 0 := fun f => by
    rw [← P.expect_sum]
    refine congrArg P.expect (funext fun ω => ?_)
    rw [sum_ite_eq, ite_eq_left (mem_image_of_mem D (mem_univ ω))]
  have total : ∑ d ∈ univ.image D, P.probOf (fun ω => D ω = d) = 1 := by
    rw [← P.expect_const 1, split fun _ => 1]
    rfl
  have each : ∀ d ∈ univ.image D,
      P.expect (fun ω => if D ω = d then h ω else 0) ≤ a * P.probOf fun ω => D ω = d := by
    intro d _
    rcases (P.probOf_nonneg fun ω => D ω = d).eq_or_lt with h0 | hd
    · rw [← h0, mul_zero]
      refine le_of_eq (sum_eq_zero fun ω _ => ?_)
      by_cases hω : D ω = d
      · rw [P.prob_eq_zero_of_probOf_eq_zero h0.symm hω, zero_mul]
      · simp only [hω, ↓reduceIte, mul_zero]
    · have := bound d hd
      rwa [expect_cond, div_le_iff₀ hd] at this
  calc P.expect h = _ := split h
    _ ≤ ∑ d ∈ univ.image D, a * P.probOf (fun ω => D ω = d) := sum_le_sum each
    _ = a := by rw [← mul_sum, total, mul_one]

/-- The same for an event: if its probability given `D = d` is at most `a` for every value `d` that
can occur, then its probability is at most `a`. -/
theorem probOf_le_of_cond_le {δ : Type*} [DecidableEq δ] (P : FinDist Ω) (D : Ω → δ)
    (F : Ω → Prop) [DecidablePred F] {a : ℝ} (bound : ∀ d (hd : 0 < P.probOf fun ω => D ω = d),
      (P.cond (fun ω => D ω = d) hd).probOf F ≤ a) :
    P.probOf F ≤ a :=
  P.expect_le_of_cond_le D _ bound

/-- An event about the first stage has the same probability when a second stage is added. -/
theorem probOf_compose_fst (P : FinDist A) (κ : A → FinDist B) (E : A → Prop) [DecidablePred E] :
    (P.compose κ).probOf (fun x => E x.1) = P.probOf E := by
  rw [probOf, expect_compose]
  exact congrArg P.expect (funext fun a => (κ a).expect_const (if E a then 1 else 0))

/-- **Conditioning on the first stage only.** Given an event `E` about the first stage, an event
about both stages has the average, over the first stage given `E`, of its second-stage
probability. -/
theorem probOf_cond_compose (P : FinDist A) (κ : A → FinDist B) (E : A → Prop) [DecidablePred E]
    (hE : 0 < P.probOf E) (hE' : 0 < (P.compose κ).probOf fun x => E x.1) (F : A × B → Prop)
    [DecidablePred F] :
    ((P.compose κ).cond (fun x => E x.1) hE').probOf F =
      (P.cond E hE).expect fun a => (κ a).probOf fun b => F (a, b) := by
  rw [probOf, expect_cond, expect_cond, probOf_compose_fst, expect_compose]
  congr 1
  refine congrArg P.expect (funext fun a => ?_)
  by_cases ha : E a
  · simp only [ha, ↓reduceIte, probOf]
  · simp only [ha, ↓reduceIte, expect_const]

/-- **A condition fixed by the conditioning.** Given `E`, let the statement `Q ω` agree with the
fixed statement `null`. If `F` has probability at most `a` given `E` whenever `null` is true, then
`Q` and `F` together have probability at most `a` given `E`, whether `null` is true or not. -/
theorem probOf_and_le_of_cond (P : FinDist Ω) {E Q F : Ω → Prop} [DecidablePred E]
    [DecidablePred F] [DecidablePred fun ω => Q ω ∧ F ω] (hE : 0 < P.probOf E) (null : Prop)
    (fixed : ∀ ω, E ω → (Q ω ↔ null)) {a : ℝ} (ha : 0 ≤ a)
    (bound : null → (P.cond E hE).probOf F ≤ a) :
    (P.cond E hE).probOf (fun ω => Q ω ∧ F ω) ≤ a := by
  by_cases holds : null
  · exact (FinDist.probOf_mono _ fun _ both => both.2).trans (bound holds)
  · refine le_trans (le_of_eq ?_) ha
    rw [probOf, expect_cond, div_eq_zero_iff]
    refine Or.inl (sum_eq_zero fun ω _ => ?_)
    by_cases hω : E ω
    · simp only [hω, (fixed ω hω).not.2 holds, false_and, ↓reduceIte, mul_zero]
    · simp only [hω, ↓reduceIte, mul_zero]

end FinDist

/-- **Independent cells.** Draw the entry of every cell `(c, i)` of an array from its own law
`μ c i`, independently. -/
def gridLaw {G I β : Type*} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype β]
    (μ : G → I → FinDist β) : FinDist (Arr G I β) :=
  FinDist.pi fun c => FinDist.pi (μ c)

/-- **Independent cells with the same law across groups are exchangeable.** The law of a cell may
depend on the instruction. It must not depend on the group. -/
theorem lawInvariant_gridLaw {G I β : Type*} [Fintype G] [DecidableEq G] [Fintype I]
    [DecidableEq I] [Fintype β] (μ : G → I → FinDist β) (same : ∀ c c' i, μ c i = μ c' i) :
    LawInvariant (Relabel G I) (gridLaw μ) fun x => x := by
  intro h γ
  have weight : ∀ x : Arr G I β, (gridLaw μ).prob (γ • x) = (gridLaw μ).prob x := fun x => by
    change ∏ c, ∏ i, (μ c i).prob (x ((γ i)⁻¹ c) i) = ∏ c, ∏ i, (μ c i).prob (x c i)
    rw [prod_comm]
    conv_rhs => rw [prod_comm]
    refine prod_congr rfl fun i _ => ?_
    rw [← Equiv.prod_comp (γ i)⁻¹ fun c => (μ c i).prob (x c i)]
    exact prod_congr rfl fun c _ => by rw [same c ((γ i)⁻¹ c) i]
  refine Fintype.sum_equiv (MulAction.toPerm γ) _ _ fun x => ?_
  simp only [MulAction.toPerm_apply, weight]

/-- Arrays with entries in a nonempty type exist. -/
instance Arr.instNonempty {G I β : Type*} [Nonempty β] : Nonempty (Arr G I β) :=
  inferInstanceAs (Nonempty (G → I → β))

/-- **Uniform data is exchangeable.** If every data set is equally likely, relabelling does not
change the law. -/
theorem lawInvariant_uniform {Γ Y : Type*} [Group Γ] [MulAction Γ Y] [Fintype Y] [Nonempty Y] :
    LawInvariant Γ (FinDist.uniform : FinDist Y) fun y => y := by
  intro h γ
  rw [FinDist.expect_uniform, FinDist.expect_uniform]
  congr 1
  exact Fintype.sum_equiv (MulAction.toPerm γ) _ _ fun _ => rfl

/-! ### Exchangeable given side information -/

section Given

variable {Γ : Type*} [Group Γ] {Y Z S Ω : Type*} [MulAction Γ Y] [MulAction Γ Z] [Fintype Ω]

variable (Γ) in
/-- **Exchangeable given side information.** Relabelling the data `f` does not change its joint
law with the side information `s`. When `s` is constant this is `LawInvariant`. -/
def LawInvariantGiven (P : FinDist Ω) (s : Ω → S) (f : Ω → Y) : Prop :=
  ∀ (h : S → Y → ℝ) (γ : Γ),
    P.expect (fun ω => h (s ω) (γ • f ω)) = P.expect fun ω => h (s ω) (f ω)

/-- Side information may be forgotten. -/
theorem LawInvariantGiven.lawInvariant {P : FinDist Ω} {s : Ω → S} {f : Ω → Y}
    (hf : LawInvariantGiven Γ P s f) : LawInvariant Γ P f :=
  fun h γ => hf (fun _ => h) γ

/-- **Fresh data is exchangeable given everything drawn before it.** If the second stage is
exchangeable for every outcome of the first, it is exchangeable given that outcome. The law of the
second stage may depend on the first in any way. -/
theorem lawInvariantGiven_compose {A B : Type*} [Fintype A] [Fintype B] (P : FinDist A)
    (κ : A → FinDist B) (f : B → Y) (each : ∀ a, LawInvariant Γ (κ a) f) :
    LawInvariantGiven Γ (P.compose κ) (fun x => x.1) fun x => f x.2 := by
  intro h γ
  simp only [FinDist.expect_compose]
  exact congrArg P.expect (funext fun a => each a (h a) γ)

/-- **Conditioning on what relabelling cannot change.** Suppose the data `f` is exchangeable given
`s`. Let `D` be a quantity computed from `s` and `f` that relabelling the data does not change, and
let `F` be a summary that relabels with the data. Then, given `D = d`, the summary is
exchangeable. -/
theorem LawInvariantGiven.cond_map {P : FinDist Ω} {s : Ω → S} {f : Ω → Y}
    (hf : LawInvariantGiven Γ P s f) {δ : Type*} [DecidableEq δ] {D : S → Y → δ}
    (blind : ∀ x (γ : Γ) y, D x (γ • y) = D x y) {F : S → Y → Z}
    (equivariant : ∀ x (γ : Γ) y, F x (γ • y) = γ • F x y) (d : δ)
    (hd : 0 < P.probOf fun ω => D (s ω) (f ω) = d) :
    LawInvariant Γ (P.cond _ hd) fun ω => F (s ω) (f ω) := by
  intro h γ
  rw [FinDist.expect_cond, FinDist.expect_cond]
  congr 1
  have key := hf (fun x y => if D x y = d then h (F x y) else 0) γ
  simpa only [blind, equivariant] using key

end Given

/-! ### Shuffles as data -/

section Shuffles

variable {Γ : Type*} [Group Γ] [Fintype Γ] {Y : Type*} [MulAction Γ Y]

/-- The probability of an event under `R` uniform, independent shuffles is its share among all
tuples of shuffles. -/
theorem probOf_uniform_shuffles (R : ℕ) (E : (Fin R → Γ) → Prop) [DecidablePred E] :
    (FinDist.uniform : FinDist (Fin R → Γ)).probOf E =
      (∑ g : Fin R → Γ, if E g then (1 : ℝ) else 0) / Fintype.card Γ ^ R := by
  rw [FinDist.probOf, FinDist.expect_uniform]
  simp

/-- The Monte Carlo rejection chance `mcRejectProb` is the probability of `p ≤ a` under uniform
shuffles. -/
theorem mcRejectProb_eq_probOf {α : Type*} [LinearOrder α] (T : Y → α) (y : Y) (R : ℕ) (a : ℝ) :
    mcRejectProb Γ T y R a =
      (FinDist.uniform : FinDist (Fin R → Γ)).probOf fun g => mcPValue T y g ≤ a :=
  (probOf_uniform_shuffles R _).symm

/-- The Monte Carlo familywise rejection chance is the probability, under uniform shuffles, that
some hypothesis of `nulls` rejects. -/
theorem mcFamilyRejectProb_eq_probOf {H α : Type*} [Fintype H] [LinearOrder α] [OrderBot α]
    (T : H → Y → α) (nulls : Finset H) (y : Y) (R : ℕ) (a : ℝ) :
    mcFamilyRejectProb Γ T nulls y R a =
      (FinDist.uniform : FinDist (Fin R → Γ)).probOf fun g => ∃ h ∈ nulls, adjMcP T h y g ≤ a :=
  (probOf_uniform_shuffles R _).symm

end Shuffles

end LeanInterp.DifferentialTreatmentTest
