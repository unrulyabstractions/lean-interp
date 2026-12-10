import LeanInterp.CompositionalAbstraction.Quantum.Classical
import LeanInterp.CompositionalAbstraction.Semantics.FStoch

/-!
# Classical channels in `QC` are those of `FStoch` (Lorenz and Tull, Example 57)

Example 57 states: "Classical channels `c : X → Y` between finite sets are precisely those of
`FStoch`, giving an embedding `FStoch ↪ QC`". This file proves both halves.

**Plain intuition.** A process between purely classical systems has `1 × 1` blocks: numbers
`f(y | x)`. Complete positivity makes each number nonnegative, and trace preservation makes them
add up to one over `y`. So the process is a stochastic matrix, a probability channel.

## Main declarations

* `QC.prob f x y`: the probability that the classical process `f` outputs `y` on input `x`.
* `QC.classicalChannelEquiv`: classical processes of `QC` are exactly stochastic matrices.
* `QC.FinStoch`: the full subcategory of `DStoch` on finite types, the paper's `FStoch`.
* `QC.fstochEmbedding`: the functor `FStoch ⥤ QC`, which is full and faithful
  (`QC.fstochEmbedding_fullyFaithful`).
-/

namespace CompositionalAbstraction.Quantum

open CategoryTheory Matrix
open scoped ComplexOrder

namespace QC

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z]

/-! ## Classical processes are stochastic matrices -/

/-- The probability `f(y | x)` that the classical process `f` outputs `y` on input `x`. -/
def prob (f : ofClassical X ⟶ ofClassical Y) (x : X) (y : Y) : ℂ := f.mat (y, (), ()) (x, (), ())

/-- Probabilities are nonnegative: the Choi matrix of the `1 × 1` block is positive. -/
theorem prob_nonneg (f : ofClassical X ⟶ ofClassical Y) (x : X) (y : Y) : 0 ≤ prob f x y :=
  (f.isKraus x y).choi_posSemidef.diag_nonneg (i := ((), ()))

/-- Probabilities are real numbers. -/
theorem prob_im (f : ofClassical X ⟶ ofClassical Y) (x : X) (y : Y) : (prob f x y).im = 0 :=
  (Complex.nonneg_iff.1 (prob_nonneg f x y)).2.symm

/-- A probability is the real number it represents. -/
theorem ofReal_re_prob (f : ofClassical X ⟶ ofClassical Y) (x : X) (y : Y) :
    (((prob f x y).re : ℝ) : ℂ) = prob f x y :=
  Complex.ext rfl (prob_im f x y).symm

/-- The probabilities of all outputs add up to one: trace preservation. -/
theorem sum_prob (f : ofClassical X ⟶ ofClassical Y) (x : X) : ∑ y, prob f x y = 1 := by
  have h := (tracePreserving_iff_sum f.mat).1 f.tracePreserving x () ()
  simp only [Fintype.sum_unique, ↓reduceIte] at h
  exact h

/-- The probabilities of the classical channel built from a stochastic matrix are its entries. -/
theorem prob_stochastic (p : X → Y → ℝ) (hp : ∀ x y, 0 ≤ p x y) (hsum : ∀ x, ∑ y, p x y = 1)
    (x : X) (y : Y) : prob (stochastic p hp hsum) x y = p x y := by
  simp [prob, stochastic, ofBlocks]

/-- Two classical processes are equal when they have the same probabilities. -/
theorem ext_prob {f g : ofClassical X ⟶ ofClassical Y} (h : ∀ x y, prob f x y = prob g x y) :
    f = g := by
  ext ⟨y, ⟨⟩, ⟨⟩⟩ ⟨x, ⟨⟩, ⟨⟩⟩
  exact h x y

/-- The probabilities of a composite: sum over the middle value. -/
theorem prob_comp (f : ofClassical X ⟶ ofClassical Y) (g : ofClassical Y ⟶ ofClassical Z) (x : X)
    (z : Z) : prob (f ≫ g) x z = ∑ y, prob f x y * prob g y z := by
  simp only [prob, comp_mat, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The probabilities of the identity: one on the diagonal. -/
theorem prob_id (x x' : X) : prob (𝟙 (ofClassical X)) x x' = if x' = x then 1 else 0 := by
  simp [prob, Matrix.one_apply]

/-- **Example 57: classical channels are stochastic matrices.** Processes between purely classical
systems correspond exactly to matrices of nonnegative reals whose rows sum to one. -/
def classicalChannelEquiv : (ofClassical X ⟶ ofClassical Y) ≃
    {p : X → Y → ℝ // (∀ x y, 0 ≤ p x y) ∧ ∀ x, ∑ y, p x y = 1} where
  toFun f := ⟨fun x y ↦ (prob f x y).re, fun x y ↦ (Complex.nonneg_iff.1 (prob_nonneg f x y)).1,
    fun x ↦ by rw [← Complex.re_sum, sum_prob, Complex.one_re]⟩
  invFun p := stochastic p.val p.property.1 p.property.2
  left_inv f := ext_prob fun x y ↦ by rw [prob_stochastic, ofReal_re_prob]
  right_inv p := Subtype.ext <| funext fun x ↦ funext fun y ↦ by
    simp only [prob_stochastic, Complex.ofReal_re]

/-! ## The embedding of `FStoch` -/

/-- The paper's **`FStoch`** (Example 3): the full subcategory of `DStoch` on finite types. -/
abbrev FinStoch : Type 1 := ObjectProperty.FullSubcategory (fun A : DStoch.{0} ↦ Finite A.carrier)

/-- The values of an object of `FStoch` form a finite type. -/
noncomputable instance (A : FinStoch) : Fintype A.obj.carrier := @Fintype.ofFinite _ A.property

/-- Values of an object of `FStoch` can be compared (by classical logic). -/
noncomputable instance (A : FinStoch) : DecidableEq A.obj.carrier := Classical.decEq _

/-- A finite type of values as a purely classical system of `QC`. -/
noncomputable abbrev finSystem (A : FinStoch) : QC := ofClassical A.obj.carrier

/-- The probabilities of a channel between finite types, as real numbers. -/
noncomputable def toRealChannel {A B : FinStoch} (f : A ⟶ B) (x : A.obj.carrier)
    (y : B.obj.carrier) : ℝ := (f.hom x y).toReal

/-- The probabilities of one input add up to one. -/
theorem sum_toRealChannel {A B : FinStoch} (f : A ⟶ B) (x : A.obj.carrier) :
    ∑ y, toRealChannel f x y = 1 := by
  have h := PMF.tsum_coe (f.hom x)
  rw [tsum_fintype] at h
  simp only [toRealChannel]
  rw [← ENNReal.toReal_sum fun y _ ↦ PMF.apply_ne_top _ y, h, ENNReal.toReal_one]

/-- The channel of `FStoch` as a process of `QC`. -/
noncomputable def finChannel {A B : FinStoch} (f : A ⟶ B) : finSystem A ⟶ finSystem B :=
  stochastic (toRealChannel f) (fun _ _ ↦ ENNReal.toReal_nonneg) (sum_toRealChannel f)

/-- The probabilities of the embedded channel are those of the channel. -/
theorem prob_finChannel {A B : FinStoch} (f : A ⟶ B) (x : A.obj.carrier) (y : B.obj.carrier) :
    prob (finChannel f) x y = toRealChannel f x y :=
  prob_stochastic _ _ _ x y

/-- **The embedding `FStoch ↪ QC`** (Example 57): a finite type becomes a classical system, and a
channel becomes the stochastic matrix of its probabilities. -/
noncomputable def fstochEmbedding : FinStoch ⥤ QC where
  obj := finSystem
  map := finChannel
  map_id A := ext_prob fun x x' ↦ by
    rw [prob_finChannel, prob_id]
    simp [toRealChannel, PMF.pure_apply, apply_ite]
  map_comp {A B C} f g := ext_prob fun x z ↦ by
    rw [prob_finChannel, prob_comp]
    simp only [prob_finChannel, toRealChannel, ObjectProperty.FullSubcategory.comp_hom,
      DStoch.comp_apply, PMF.bind_apply, tsum_fintype]
    rw [ENNReal.toReal_sum fun y _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)]
    push_cast [ENNReal.toReal_mul]
    rfl

/-- The embedding is faithful: different channels have different probabilities. -/
instance : fstochEmbedding.Faithful where
  map_injective {A B} f g h := by
    ext1
    funext x
    refine PMF.ext fun y ↦ ?_
    have hxy := congrArg (fun k : finSystem A ⟶ finSystem B ↦ prob k x y) h
    simp only [fstochEmbedding, prob_finChannel, Complex.ofReal_inj, toRealChannel] at hxy
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 hxy

/-- The embedding is full: every classical process of `QC` between finite types comes from a
channel of `FStoch`. -/
instance : fstochEmbedding.Full where
  map_surjective {A B} k := by
    change finSystem A ⟶ finSystem B at k
    have hre : ∀ x y, 0 ≤ (prob k x y).re := fun x y ↦ (Complex.nonneg_iff.1 (prob_nonneg k x y)).1
    have hsum : ∀ x, ∑ y, ENNReal.ofReal (prob k x y).re = 1 := fun x ↦ by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hre x y, ← Complex.re_sum, sum_prob,
        Complex.one_re, ENNReal.ofReal_one]
    refine ⟨ObjectProperty.homMk fun x ↦ PMF.ofFintype _ (hsum x), ext_prob fun x y ↦ ?_⟩
    simp only [fstochEmbedding, prob_finChannel, toRealChannel, ObjectProperty.homMk_hom,
      PMF.ofFintype_apply, ENNReal.toReal_ofReal (hre x y)]
    exact ofReal_re_prob k x y

/-- **`FStoch` sits inside `QC`** as a full subcategory: the embedding is fully faithful. -/
noncomputable def fstochEmbedding_fullyFaithful : fstochEmbedding.FullyFaithful :=
  .ofFullyFaithful _

end QC

end CompositionalAbstraction.Quantum
