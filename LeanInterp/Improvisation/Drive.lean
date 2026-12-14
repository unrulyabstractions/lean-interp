import LeanInterp.Common.Information

/-!
# Driving information: what the narrative merges can still move the next meaning

This file formalizes the exact core of result M2 of the improvisation design. A self moves
through signals by a finite Markov chain `P`. It narrates each signal by a code `f`. The
**driving information** `D(f)` asks how much the present signal, beyond its meaning, tells about
the next meaning. In information-theoretic terms it is the conditional mutual information
`I(f X' ; X | f X)` when `X` has law `π` and `X'` follows `P`. The standard formula for that
quantity is the average divergence

`D(f) = ∑_x π(x) · KL( law of f X' given X = x ‖ law of f X' given f X = f x )`.

We take this formula as the definition. The library has no conditional mutual information, so
the identification with `I(f X' ; X | f X)` is the textbook identity (assuming `π` is normalized,
`∑ x, π x = 1`; the formula itself is positively `1`-homogeneous in `π`), not a Lean theorem.

The quantity is known: it is the informational-closure measure of Bertschinger, Olbrich, Ay and
Jost (2006) and Pfante et al. (2014). Its zero set is strong lumpability (Kemeny and Snell). We
prove that zero set here: with `π` of full support, `D(f) = 0` exactly when signals with the same
meaning give the same law of the next meaning.

**Where the reading stops.** `D(f) > 0` says that something the narrative merges moves the
narrative. It never says what. Enigma is contentless in the sources; a fibre stands in for the
remainder and does not depict it.

## Main declarations

* `Improvisation.klDiv_nonneg_of_absCont`, `Improvisation.klDiv_eq_zero_iff_of_absCont`: Gibbs'
  inequality when the second law may vanish where the first does.
* `Improvisation.Chain`: a finite Markov chain on signals.
* `Improvisation.Chain.meaningLaw`, `Improvisation.Chain.fibreLaw`: the law of the next meaning
  given the signal, and given only the meaning.
* `Improvisation.Chain.drivingInfo`: the driving information `D(f)`.
* `Improvisation.Chain.IsLumpableCode`: strong lumpability of a code.
* `Improvisation.Chain.drivingInfo_nonneg`, `Improvisation.Chain.drivingInfo_eq_zero_iff`.
-/

namespace LeanInterp.Improvisation

open Finset

/-! ## Gibbs' inequality with absolute continuity -/

section Gibbs

variable {A : Type*} [Fintype A]

/-- One term of a divergence dominates the difference of masses: `p ln(p / q) ≥ p - q` when
`p, q ≥ 0` and `q = 0` forces `p = 0`. -/
private theorem term_ge {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hac : q = 0 → p = 0) :
    p - q ≤ p * Real.log (p / q) := by
  rcases hp.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, zero_sub]
    exact neg_nonpos.2 hq
  · have hqpos : 0 < q := hq.lt_of_ne fun h ↦ hpos.ne' (hac h.symm)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hqpos hpos)
    rw [← inv_div, Real.log_inv]
    have key : p * (q / p - 1) = q - p := by field_simp
    nlinarith [key]

/-- The term bound is an equality only when `p = q`. -/
private theorem term_eq_iff {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hac : q = 0 → p = 0) :
    p * Real.log (p / q) - (p - q) = 0 ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  swap
  · rw [h, sub_self, sub_zero]
    rcases eq_or_ne q 0 with h0 | h0
    · rw [h0, zero_mul]
    · rw [div_self h0, Real.log_one, mul_zero]
  rcases hp.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, zero_sub, zero_sub, neg_neg] at h
    rw [← h0, h]
  · have hqpos : 0 < q := hq.lt_of_ne fun h ↦ hpos.ne' (hac h.symm)
    by_contra hne
    have hratio : q / p ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hpos.ne').1 h1).symm
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hqpos hpos) hratio
    rw [← inv_div, Real.log_inv] at h
    have key : p * (q / p - 1) = q - p := by field_simp
    nlinarith [key]

/-- **Gibbs' inequality, allowing zeros.** The divergence `D(p ‖ q)` is nonnegative when `p` and
`q` are nonnegative with equal mass and `q(a) = 0` forces `p(a) = 0`. This extends
`LeanInterp.klDiv_nonneg`, which asks `q > 0`. -/
theorem klDiv_nonneg_of_absCont {p q : A → ℝ} (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hac : ∀ a, q a = 0 → p a = 0) (mass : ∑ a, p a = ∑ a, q a) : 0 ≤ klDiv p q := by
  have h := sum_le_sum fun a (_ : a ∈ univ) ↦ term_ge (hp a) (hq a) (hac a)
  rw [sum_sub_distrib, mass, sub_self] at h
  exact h

/-- **The divergence vanishes only between equal laws** (same hypotheses as
`klDiv_nonneg_of_absCont`). -/
theorem klDiv_eq_zero_iff_of_absCont {p q : A → ℝ} (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hac : ∀ a, q a = 0 → p a = 0) (mass : ∑ a, p a = ∑ a, q a) : klDiv p q = 0 ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ klDiv_self p⟩
  have hsum : ∑ a, (p a * Real.log (p a / q a) - (p a - q a)) = 0 := by
    rw [sum_sub_distrib, sum_sub_distrib, mass, sub_self, sub_zero]
    exact h
  have hnonneg : ∀ a ∈ univ, 0 ≤ p a * Real.log (p a / q a) - (p a - q a) :=
    fun a _ ↦ sub_nonneg.2 (term_ge (hp a) (hq a) (hac a))
  funext a
  exact (term_eq_iff (hp a) (hq a) (hac a)).1 ((sum_eq_zero_iff_of_nonneg hnonneg).1 hsum a
    (mem_univ a))

end Gibbs

/-! ## Finite chains and codes -/

/-- **A finite Markov chain on signals** (M2): a row-stochastic matrix. `P x y` is the chance
that the next signal is `y` when the present signal is `x`. In the design this is the closed loop
of the agent with its world and its partners. -/
structure Chain (Sig : Type*) [Fintype Sig] where
  /-- The transition probabilities. -/
  P : Sig → Sig → ℝ
  /-- Probabilities are nonnegative. -/
  nonneg : ∀ x y, 0 ≤ P x y
  /-- Each row sums to one. -/
  row_sum : ∀ x, ∑ y, P x y = 1

namespace Chain

variable {Sig N : Type*} [Fintype Sig] [DecidableEq N]
variable (K : Chain Sig) (π : Sig → ℝ) (f : Sig → N)

/-- **The law of the next meaning given the present signal**: the chance that the next signal has
meaning `n`, from signal `x`. -/
def meaningLaw (x : Sig) (n : N) : ℝ := ∑ y ∈ univ.filter (fun y ↦ f y = n), K.P x y

/-- The weight `π(f⁻¹ m)` of the signals with meaning `m`. -/
def fibreWeight (m : N) : ℝ := ∑ x ∈ univ.filter (fun x ↦ f x = m), π x

/-- **The law of the next meaning given only the present meaning** `m`: the `π`-weighted average
of `meaningLaw x` over the signals `x` with meaning `m`. -/
noncomputable def fibreLaw (m n : N) : ℝ :=
  (∑ x ∈ univ.filter (fun x ↦ f x = m), π x * K.meaningLaw f x n) / fibreWeight π f m

/-- **Driving information** `D(f)` (M2): the `π`-average divergence between the law of the next
meaning given the signal and given only its meaning. It is the closed form of
`I(f X' ; X | f X)`, the informational-closure defect. -/
noncomputable def drivingInfo [Fintype N] : ℝ :=
  ∑ x, π x * klDiv (K.meaningLaw f x) (K.fibreLaw π f (f x))

/-- **Strong lumpability of a code** (Kemeny and Snell): two signals with the same meaning give
the same law of the next meaning. This is the real-matrix form of `DStoch.IsLumpable` for a chain,
with both coarse-grainings equal to `f`. -/
def IsLumpableCode : Prop := ∀ x x', f x = f x' → K.meaningLaw f x = K.meaningLaw f x'

/-! ### Basic facts about the two laws -/

/-- The law of the next meaning is nonnegative. -/
theorem meaningLaw_nonneg (x : Sig) (n : N) : 0 ≤ K.meaningLaw f x n :=
  sum_nonneg fun y _ ↦ K.nonneg x y

/-- The law of the next meaning sums to one. -/
theorem sum_meaningLaw [Fintype N] (x : Sig) : ∑ n, K.meaningLaw f x n = 1 := by
  simp only [meaningLaw]
  rw [sum_fiberwise univ f (K.P x), K.row_sum]

variable {π}

/-- The fibre of a signal has positive weight when `π` has full support. -/
theorem fibreWeight_pos (hπ : ∀ x, 0 < π x) (x : Sig) : 0 < fibreWeight π f (f x) :=
  sum_pos (fun y _ ↦ hπ y) ⟨x, mem_filter.2 ⟨mem_univ x, rfl⟩⟩

/-- The law of the next meaning given the meaning is nonnegative. -/
theorem fibreLaw_nonneg (hπ : ∀ x, 0 < π x) (x : Sig) (n : N) : 0 ≤ K.fibreLaw π f (f x) n :=
  div_nonneg (sum_nonneg fun y _ ↦ mul_nonneg (hπ y).le (K.meaningLaw_nonneg f y n))
    (fibreWeight_pos f hπ x).le

/-- The law of the next meaning given the meaning sums to one. -/
theorem sum_fibreLaw [Fintype N] (hπ : ∀ x, 0 < π x) (x : Sig) :
    ∑ n, K.fibreLaw π f (f x) n = 1 := by
  simp only [fibreLaw]
  rw [← sum_div, sum_comm]
  simp only [← mul_sum, sum_meaningLaw, mul_one]
  exact div_self (fibreWeight_pos f hπ x).ne'

/-- **Absolute continuity.** If the meaning-level law gives `n` no chance, then neither does the
signal-level law: the average includes the signal itself with positive weight. -/
theorem meaningLaw_eq_zero_of_fibreLaw (hπ : ∀ x, 0 < π x) (x : Sig) (n : N)
    (h : K.fibreLaw π f (f x) n = 0) : K.meaningLaw f x n = 0 := by
  have hW := fibreWeight_pos f hπ x
  have hnum : ∑ y ∈ univ.filter (fun y ↦ f y = f x), π y * K.meaningLaw f y n = 0 := by
    rw [fibreLaw, div_eq_zero_iff] at h
    exact h.resolve_right hW.ne'
  have hterm := (sum_eq_zero_iff_of_nonneg fun y _ ↦
    mul_nonneg (hπ y).le (K.meaningLaw_nonneg f y n)).1 hnum x (mem_filter.2 ⟨mem_univ x, rfl⟩)
  exact (mul_eq_zero.1 hterm).resolve_left (hπ x).ne'

/-- Each signal's divergence term is nonnegative. -/
theorem klDiv_term_nonneg [Fintype N] (hπ : ∀ x, 0 < π x) (x : Sig) :
    0 ≤ klDiv (K.meaningLaw f x) (K.fibreLaw π f (f x)) :=
  klDiv_nonneg_of_absCont (K.meaningLaw_nonneg f x) (K.fibreLaw_nonneg f hπ x)
    (K.meaningLaw_eq_zero_of_fibreLaw f hπ x)
    ((K.sum_meaningLaw f x).trans (K.sum_fibreLaw f hπ x).symm)

/-- Under lumpability the meaning-level law is the signal-level law: it averages equal laws. -/
theorem fibreLaw_eq_of_lumpable (hπ : ∀ x, 0 < π x) (hl : K.IsLumpableCode f) (x : Sig) :
    K.fibreLaw π f (f x) = K.meaningLaw f x := by
  funext n
  have hW := (fibreWeight_pos f hπ x).ne'
  rw [fibreLaw, div_eq_iff hW, fibreWeight, mul_sum]
  refine sum_congr rfl fun y hy ↦ ?_
  rw [hl y x (mem_filter.1 hy).2, mul_comm]

/-! ### The zero set of the driving information -/

/-- **Driving information is nonnegative** (M2), when `π` has full support. -/
theorem drivingInfo_nonneg [Fintype N] (hπ : ∀ x, 0 < π x) : 0 ≤ K.drivingInfo π f :=
  sum_nonneg fun x _ ↦ mul_nonneg (hπ x).le (K.klDiv_term_nonneg f hπ x)

/-- **Driving information vanishes exactly on lumpable codes** (M2; Kemeny and Snell). With `π`
of full support, `D(f) = 0` exactly when signals that share a meaning give the same law of the
next meaning. So `D(f) > 0` exactly when something the code merges moves the next meaning. -/
theorem drivingInfo_eq_zero_iff [Fintype N] (hπ : ∀ x, 0 < π x) :
    K.drivingInfo π f = 0 ↔ K.IsLumpableCode f := by
  constructor
  · intro h
    have hterm := (sum_eq_zero_iff_of_nonneg fun x _ ↦
      mul_nonneg (hπ x).le (K.klDiv_term_nonneg f hπ x)).1 h
    have heq : ∀ x, K.meaningLaw f x = K.fibreLaw π f (f x) := fun x ↦
      (klDiv_eq_zero_iff_of_absCont (K.meaningLaw_nonneg f x) (K.fibreLaw_nonneg f hπ x)
        (K.meaningLaw_eq_zero_of_fibreLaw f hπ x)
        ((K.sum_meaningLaw f x).trans (K.sum_fibreLaw f hπ x).symm)).1
        ((mul_eq_zero.1 (hterm x (mem_univ x))).resolve_left (hπ x).ne')
    intro x x' hxx
    rw [heq x, heq x', hxx]
  · intro hl
    refine sum_eq_zero fun x _ ↦ ?_
    rw [K.fibreLaw_eq_of_lumpable f hπ hl x, klDiv_self, mul_zero]

/-- **A positive drive** (M2): a code that is not lumpable has `D(f) > 0`. -/
theorem drivingInfo_pos_of_not_lumpable [Fintype N] (hπ : ∀ x, 0 < π x)
    (hl : ¬ K.IsLumpableCode f) :
    0 < K.drivingInfo π f :=
  (K.drivingInfo_nonneg f hπ).lt_of_ne fun h ↦ hl ((K.drivingInfo_eq_zero_iff f hπ).1 h.symm)

end Chain

/-! ## Sanity: the three-step cycle -/

/-- **The three-step cycle** `0 → 1 → 2 → 0`: a deterministic chain on three signals. -/
def cycle3 : Chain (Fin 3) where
  P x y := if y = x + 1 then 1 else 0
  nonneg x y := by split_ifs <;> norm_num
  row_sum x := by simp only [sum_ite_eq', mem_univ, ite_true]

/-- **Sanity check.** On the three-step cycle the code "is the signal `0`?" is not lumpable:
signals `1` and `2` share the meaning `false`, but only `2` moves to `0`. So under the uniform law
its driving information is positive, and the hypotheses of `drivingInfo_eq_zero_iff` hold. -/
theorem cycle3_drivingInfo_pos :
    0 < cycle3.drivingInfo (fun _ ↦ 1 / 3) (fun x : Fin 3 ↦ decide (x = 0)) := by
  refine Chain.drivingInfo_pos_of_not_lumpable _ _ (fun _ ↦ by norm_num) fun hl ↦ ?_
  have h := congrFun (hl 1 2 (by decide)) true
  simp [Chain.meaningLaw, cycle3] at h

end LeanInterp.Improvisation
