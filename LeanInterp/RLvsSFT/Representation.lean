import LeanInterp.RLForLLM.Softmax

/-!
# Representations versus logits: which output changes need a new representation?

A language model at one context computes a **representation** `φ ∈ ℝ^d` and scores each output
`y` by a logit `⟨w_y, φ⟩`, with one **readout** vector `w_y` per output. The output law is the
softmax `π(y) ∝ exp ⟨w_y, φ⟩`. We ask which output laws can be reached by changing only the
readout `W = (w_y)`, and which need a change of `φ`.

* **One context, readout only.** If `φ ≠ 0`, every law of full support is reached by a new readout
  (`readout_reaches`). No condition on `d` or on `|Y|` is needed.
* **One context, representation only.** With the readout fixed, every law of full support is
  reached by a new `φ` when the readout vectors are affinely independent
  (`representation_reaches`). This forces `d ≥ |Y| − 1`.
* **Many contexts, shared representation map.** Fix the representations `φ(x)` of several contexts
  and change only the shared readout. If the `φ(x)` are linearly independent, every family of
  full-support target laws is reached (`readout_reaches_family`). Without that hypothesis it can
  fail: two contexts with `φ(1) = −φ(0)` cannot both be steered to the law `(2/3, 1/3)`, while a
  new representation reaches both (`readout_fails_two_contexts`). So some behavior changes force a
  representation change.

## Main declarations

* `logitsOf`: the logits `⟨w_y, φ⟩`.
* `softmaxPolicy_log`, `softmaxPolicy_add_const`, `softmaxPolicy_ratio`: softmax facts.
* `mulVec_surjective_of_linearIndependent_rows`: a matrix with independent rows is onto.
* `readout_reaches`, `AffinelyIndependent'`, `representation_reaches`, `readout_reaches_family`.
* `readout_fails_two_contexts`: **counterexample** for a shared representation map.
-/

namespace LeanInterp.RLvsSFT

open Finset Real Matrix LeanInterp LeanInterp.RLForLLM

variable {Y : Type*} [Fintype Y] {d : ℕ}

/-- **The logits of a softmax readout**: output `y` scores `⟨w_y, φ⟩`. -/
def logitsOf (W : Y → Fin d → ℝ) (φ : Fin d → ℝ) : Y → ℝ := fun y => W y ⬝ᵥ φ

/-! ### Softmax facts -/

/-- **The softmax of the log-probabilities is the law itself**, for a law of full support. -/
theorem softmaxPolicy_log {q : Y → ℝ} (hq : IsProbabilityVector q) (hpos : ∀ y, 0 < q y) :
    softmaxPolicy (fun y => log (q y)) = q := by
  funext y
  simp only [softmaxPolicy, exp_log (hpos _), hq.2, div_one]

/-- **Adding a constant to every logit leaves the softmax unchanged.** -/
theorem softmaxPolicy_add_const (θ : Y → ℝ) (c : ℝ) :
    softmaxPolicy (fun y => θ y + c) = softmaxPolicy θ := by
  funext y
  simp only [softmaxPolicy, exp_add, ← sum_mul]
  rw [mul_div_mul_right _ _ (exp_pos c).ne']

/-- **Softmax ratios are exponentiated logit gaps**: `π(y) / π(z) = exp (θ(y) − θ(z))`. -/
theorem softmaxPolicy_ratio (θ : Y → ℝ) (y z : Y) :
    softmaxPolicy θ y / softmaxPolicy θ z = exp (θ y - θ z) := by
  have hD : (∑ k, exp (θ k)) ≠ 0 := (sum_pos (fun k _ => exp_pos (θ k))
    ⟨y, mem_univ y⟩).ne'
  rw [softmaxPolicy, softmaxPolicy, div_div_div_cancel_right₀ hD, exp_sub]

/-- **A matrix whose rows are linearly independent maps onto its target space.** -/
theorem mulVec_surjective_of_linearIndependent_rows {m k : Type*} [Finite m] [Fintype k]
    (A : Matrix m k ℝ) (h : LinearIndependent ℝ fun i => A i) :
    Function.Surjective A.mulVec := by
  have := Fintype.ofFinite m
  have hrank : A.rank = Fintype.card m := by
    rw [← Matrix.finrank_span_range_row]
    exact finrank_span_eq_card h
  have htop : LinearMap.range A.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, Matrix.finrank_range_mulVecLin]
    exact hrank
  intro v
  obtain ⟨w, hw⟩ : v ∈ LinearMap.range A.mulVecLin := htop ▸ Submodule.mem_top
  exact ⟨w, hw⟩

/-! ### One context -/

/-- **One context: a new readout reaches every law of full support.** If the representation `φ`
is nonzero, then for every law `q` of full support there is a readout `W` with
`softmax ⟨w_y, φ⟩ = q`. The readout `w_y = (ln q(y) / ‖φ‖²) φ` works. -/
theorem readout_reaches {φ : Fin d → ℝ} (hφ : φ ≠ 0) {q : Y → ℝ} (hq : IsProbabilityVector q)
    (hpos : ∀ y, 0 < q y) : ∃ W : Y → Fin d → ℝ, softmaxPolicy (logitsOf W φ) = q := by
  have hn : φ ⬝ᵥ φ ≠ 0 := fun h => hφ (dotProduct_self_eq_zero.1 h)
  refine ⟨fun y => (log (q y) / (φ ⬝ᵥ φ)) • φ, ?_⟩
  have hlog : logitsOf (fun y => (log (q y) / (φ ⬝ᵥ φ)) • φ) φ = fun y => log (q y) := by
    funext y
    simp only [logitsOf, smul_dotProduct, smul_eq_mul]
    field_simp
  rw [hlog, softmaxPolicy_log hq hpos]

/-- **Affine independence of the readout vectors**: no nonzero weights summing to zero combine the
`w_y` into the zero vector. It is Mathlib's `AffineIndependent ℝ W` written with weights
(`affinelyIndependent'_iff`). -/
def AffinelyIndependent' (W : Y → Fin d → ℝ) : Prop :=
  ∀ c : Y → ℝ, ∑ y, c y = 0 → ∑ y, c y • W y = 0 → c = 0

/-- The weighted form agrees with Mathlib's affine independence. -/
theorem affinelyIndependent'_iff (W : Y → Fin d → ℝ) :
    AffinelyIndependent' W ↔ AffineIndependent ℝ W := by
  rw [affineIndependent_iff_of_fintype]
  refine forall_congr' fun c => imp_congr_right fun hc => ?_
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hc 0,
    Finset.weightedVSubOfPoint_apply]
  simp only [vsub_eq_sub, sub_zero, funext_iff, Pi.zero_apply]

/-- The readout vector `w_y` with a leading coordinate `1`. -/
def augment (W : Y → Fin d → ℝ) (y : Y) : Fin (d + 1) → ℝ := Fin.cons 1 (W y)

/-- Affinely independent readout vectors have linearly independent augmented vectors. -/
theorem linearIndependent_augment {W : Y → Fin d → ℝ} (hW : AffinelyIndependent' W) :
    LinearIndependent ℝ (augment W) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hcoord : ∀ j, ∑ y, g y * augment W y j = 0 := fun j => by
    have := congrFun hg j
    simpa [Finset.sum_apply] using this
  have hsum : ∑ y, g y = 0 := by simpa [augment] using hcoord 0
  have hcomb : ∑ y, g y • W y = 0 := by
    funext j
    simpa [augment, Finset.sum_apply] using hcoord j.succ
  exact fun y => congrFun (hW g hsum hcomb) y

omit [Fintype Y] in
/-- The augmented vector against `v` is `v₀ + ⟨w_y, tail v⟩`. -/
theorem augment_dotProduct (W : Y → Fin d → ℝ) (y : Y) (v : Fin (d + 1) → ℝ) :
    augment W y ⬝ᵥ v = v 0 + W y ⬝ᵥ Fin.tail v := by
  simp only [dotProduct, Fin.sum_univ_succ, augment, Fin.cons_zero, Fin.cons_succ, one_mul,
    Fin.tail]

/-- **One context: a new representation reaches every law of full support**, when the readout
vectors are affinely independent. For every law `q` of full support there is a representation `φ`
with `softmax ⟨w_y, φ⟩ = q`. Solve `v₀ + ⟨w_y, φ⟩ = ln q(y)` for `(v₀, φ)`; the constant `v₀`
does not change the softmax. -/
theorem representation_reaches {W : Y → Fin d → ℝ} (hW : AffinelyIndependent' W)
    {q : Y → ℝ} (hq : IsProbabilityVector q) (hpos : ∀ y, 0 < q y) :
    ∃ φ : Fin d → ℝ, softmaxPolicy (logitsOf W φ) = q := by
  obtain ⟨v, hv⟩ := mulVec_surjective_of_linearIndependent_rows (fun y => augment W y)
    (linearIndependent_augment hW) (fun y => log (q y))
  refine ⟨Fin.tail v, ?_⟩
  have hlog : logitsOf W (Fin.tail v) = fun y => log (q y) + -v 0 := by
    funext y
    have := congrFun hv y
    simp only [mulVec, augment_dotProduct] at this
    simp only [logitsOf]
    linarith
  rw [hlog, softmaxPolicy_add_const, softmaxPolicy_log hq hpos]

/-! ### Many contexts -/

/-- **Many contexts: a shared readout reaches every family of laws**, when the representations of
the contexts are linearly independent. For every family `q(x)` of full-support laws there is one
readout `W` with `softmax ⟨w_y, φ(x)⟩ = q(x)` at every context `x`. -/
theorem readout_reaches_family {X : Type*} [Finite X] {Φ : X → Fin d → ℝ}
    (hΦ : LinearIndependent ℝ Φ) {q : X → Y → ℝ} (hq : ∀ x, IsProbabilityVector (q x))
    (hpos : ∀ x y, 0 < q x y) :
    ∃ W : Y → Fin d → ℝ, ∀ x, softmaxPolicy (logitsOf W (Φ x)) = q x := by
  have hsurj := mulVec_surjective_of_linearIndependent_rows (fun x => Φ x) hΦ
  choose W hW using fun y => hsurj fun x => log (q x y)
  refine ⟨W, fun x => ?_⟩
  have hlog : logitsOf W (Φ x) = fun y => log (q x y) := by
    funext y
    simpa [logitsOf, mulVec, dotProduct_comm] using congrFun (hW y) x
  rw [hlog, softmaxPolicy_log (hq x) (hpos x)]

/-- The target law `(2/3, 1/3)` on two outputs. -/
noncomputable def twoThirds : Fin 2 → ℝ := ![2 / 3, 1 / 3]

/-- `twoThirds` is a probability vector of full support. -/
theorem twoThirds_isProbabilityVector : IsProbabilityVector twoThirds ∧ ∀ y, 0 < twoThirds y :=
  ⟨⟨fun y => by fin_cases y <;> norm_num [twoThirds], by
    simp only [twoThirds, Fin.sum_univ_two]; norm_num⟩,
    fun y => by fin_cases y <;> norm_num [twoThirds]⟩

/-- Two contexts with opposite one-dimensional representations `1` and `−1`. -/
def oppositeReps : Fin 2 → Fin 1 → ℝ := ![![1], ![-1]]

/-- **Counterexample: a shared representation map can block a behavior change.** The two contexts
have distinct nonzero representations `φ(0) = 1` and `φ(1) = −1`. No readout makes both output
laws equal to `(2/3, 1/3)`: the logit gap would be `ln 2` at one context and `−ln 2` at the other.
A new representation, `φ(0) = φ(1) = 1`, reaches both laws with a suitable readout. The logits
`⟨w_y, φ⟩` have no bias term; a readout bias or a constant feature would reach both laws. -/
theorem readout_fails_two_contexts :
    oppositeReps 0 ≠ oppositeReps 1 ∧ (∀ x, oppositeReps x ≠ 0) ∧
    (¬ ∃ W : Fin 2 → Fin 1 → ℝ, ∀ x, softmaxPolicy (logitsOf W (oppositeReps x)) = twoThirds) ∧
    ∃ (Φ' : Fin 2 → Fin 1 → ℝ) (W' : Fin 2 → Fin 1 → ℝ),
      ∀ x, softmaxPolicy (logitsOf W' (Φ' x)) = twoThirds := by
  obtain ⟨hq, hpos⟩ := twoThirds_isProbabilityVector
  refine ⟨fun h => ?_, fun x h => ?_, ?_, ?_⟩
  · have := congrFun h 0
    norm_num [oppositeReps] at this
  · have := congrFun h 0
    fin_cases x <;> norm_num [oppositeReps] at this
  · rintro ⟨W, hW⟩
    have gap : ∀ x, exp (logitsOf W (oppositeReps x) 0 - logitsOf W (oppositeReps x) 1) = 2 :=
      fun x => by
        rw [← softmaxPolicy_ratio, hW x]
        norm_num [twoThirds]
    have g0 := gap 0
    have g1 := gap 1
    simp only [logitsOf, oppositeReps, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_neg] at g0 g1
    have hprod := congrArg₂ (· * ·) g0 g1
    simp only [← exp_add] at hprod
    norm_num at hprod
  · obtain ⟨W', hW'⟩ := readout_reaches (φ := ![1]) (by simp) hq hpos
    exact ⟨fun _ => ![1], W', fun _ => hW'⟩

/-- **Sanity check for `readout_reaches_family`**: the standard basis vectors of `ℝ²` are
linearly independent representations of two contexts, so a shared readout steers them to any two
laws, here `(2/3, 1/3)` and `(1/3, 2/3)`. -/
theorem readout_family_sanity :
    ∃ W : Fin 2 → Fin 2 → ℝ,
      softmaxPolicy (logitsOf W (Pi.single 0 1)) = twoThirds ∧
      softmaxPolicy (logitsOf W (Pi.single 1 1)) = ![1 / 3, 2 / 3] := by
  have hΦ : LinearIndependent ℝ (fun x : Fin 2 => (Pi.single x 1 : Fin 2 → ℝ)) :=
    Pi.linearIndependent_single_one (Fin 2) ℝ
  obtain ⟨hq, hpos⟩ := twoThirds_isProbabilityVector
  have hq' : IsProbabilityVector (![1 / 3, 2 / 3] : Fin 2 → ℝ) :=
    ⟨fun y => by fin_cases y <;> norm_num, by simp only [Fin.sum_univ_two]; norm_num⟩
  have hpos' : ∀ y, (0 : ℝ) < (![1 / 3, 2 / 3] : Fin 2 → ℝ) y := fun y => by
    fin_cases y <;> norm_num
  obtain ⟨W, hW⟩ := readout_reaches_family hΦ (q := ![twoThirds, ![1 / 3, 2 / 3]])
    (fun x => by fin_cases x; exacts [hq, hq'])
    (fun x y => by fin_cases x; exacts [hpos y, hpos' y])
  exact ⟨W, hW 0, hW 1⟩

/-- The corner readout `w = (0, 0), (1, 0), (0, 1)`: three outputs, two features. -/
def cornerReadout : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![0, 1]]

/-- **Sanity check for `representation_reaches`**: the corner readout is affinely independent, so
a new representation alone reaches the law `(1/2, 1/4, 1/4)`. -/
theorem representation_sanity :
    AffinelyIndependent' cornerReadout ∧
    ∃ φ : Fin 2 → ℝ, softmaxPolicy (logitsOf cornerReadout φ) = ![1 / 2, 1 / 4, 1 / 4] := by
  have hW : AffinelyIndependent' cornerReadout := by
    intro c hsum hcomb
    have h0 := congrFun hcomb 0
    have h1 := congrFun hcomb 1
    simp only [cornerReadout, Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Pi.zero_apply, mul_zero, mul_one, zero_add, add_zero] at h0 h1
    rw [Fin.sum_univ_three] at hsum
    funext y
    fin_cases y <;> simp <;> linarith
  refine ⟨hW, representation_reaches hW ⟨fun y => ?_, ?_⟩ fun y => ?_⟩
  · fin_cases y <;> norm_num
  · simp only [Fin.sum_univ_three]; norm_num
  · fin_cases y <;> norm_num

end LeanInterp.RLvsSFT
