import Mathlib

/-!
# Fidelity to the generator bounds the distinguishability of subcircuits (post 2, finding D)

Post 2 asks: "Under what conditions does full-model fidelity to the ground truth constrain the
distinguishability of its subcircuits?" Observational tests rank candidate subcircuits by how
often they agree with the full model `f`. We would rather rank them by how often they agree with
the generator `g`, the function that produced the training labels.

For agreement measured as a weighted fraction of matching outputs, the two rankings cannot drift
far apart. A subcircuit's agreement with `f` and its agreement with `g` differ by at most the
weighted fraction of inputs on which `f` and `g` disagree. So when two candidates are separated by
more than twice that disagreement, the model and the generator rank them the same way. When the
model is far from the generator, the rankings can flip. We give a witness on XOR.

## Main declarations

* `agreement`, `disagreement`: the weighted fractions of matching and differing outputs.
* `abs_agreement_sub_le`: `|agree(S, f) − agree(S, g)| ≤ disagree(f, g)`.
* `agreement_lt_of_gap`, `ranking_iff_of_gap`: rankings agree once the gap exceeds `2 · disagree`.
* `uniformWeight`, `agreement_canonical`: match rates on the four canonical inputs.
* `ranking_flip`: a model far from its generator reverses the ranking of two subcircuits.
-/

namespace WhichCircuit

variable {X Y : Type*} [DecidableEq Y]

/-- The **agreement** of two functions on a finite set of inputs `D` with weights `w`: the
weighted fraction of inputs on which they give the same output. With weights `1` this is the bit
match rate of `observational.py`. -/
noncomputable def agreement (w : X → ℝ) (D : Finset X) (f g : X → Y) : ℝ :=
  (∑ x ∈ D, if f x = g x then w x else 0) / ∑ x ∈ D, w x

/-- The **disagreement** of two functions on `D` with weights `w`: the weighted fraction of inputs
on which their outputs differ. -/
noncomputable def disagreement (w : X → ℝ) (D : Finset X) (f g : X → Y) : ℝ :=
  (∑ x ∈ D, if f x = g x then 0 else w x) / ∑ x ∈ D, w x

/-- On one input, the change in the agreement indicator of `S` when the reference moves from `f`
to `g` is at most the weight of the input, and it is `0` when `f` and `g` agree there. -/
theorem abs_ite_sub_ite_le {w : ℝ} (hw : 0 ≤ w) (s a b : Y) :
    |(if s = a then w else 0) - (if s = b then w else 0)| ≤ if a = b then 0 else w := by
  by_cases hab : a = b
  · simp [hab]
  · by_cases hsa : s = a <;> by_cases hsb : s = b <;> simp_all [abs_of_nonneg]

/-- **Agreement with the model and agreement with the generator differ by at most their
disagreement.** For any subcircuit `S`, any nonnegative weights and any finite domain,
`|agree(S, f) − agree(S, g)| ≤ disagree(f, g)`. -/
theorem abs_agreement_sub_le {w : X → ℝ} {D : Finset X} (hw : ∀ x ∈ D, 0 ≤ w x)
    (S f g : X → Y) : |agreement w D S f - agreement w D S g| ≤ disagreement w D f g := by
  have htot : 0 ≤ ∑ x ∈ D, w x := Finset.sum_nonneg hw
  rw [agreement, agreement, disagreement, ← sub_div, abs_div, abs_of_nonneg htot,
    ← Finset.sum_sub_distrib]
  refine div_le_div_of_nonneg_right ?_ htot
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun x hx => abs_ite_sub_ite_le (hw x hx) _ _ _)

/-- **A large gap survives the change of reference.** If `S₁` beats `S₂` in agreement with the
generator `g` by more than `2 · disagree(f, g)`, then `S₁` also beats `S₂` in agreement with the
model `f`. -/
theorem agreement_lt_of_gap {w : X → ℝ} {D : Finset X} (hw : ∀ x ∈ D, 0 ≤ w x)
    {S₁ S₂ f g : X → Y}
    (hgap : agreement w D S₂ g + 2 * disagreement w D f g < agreement w D S₁ g) :
    agreement w D S₂ f < agreement w D S₁ f := by
  have h₁ := abs_le.mp (abs_agreement_sub_le hw S₁ f g)
  have h₂ := abs_le.mp (abs_agreement_sub_le hw S₂ f g)
  linarith [h₁.1, h₂.2]

/-- **Rankings by the model and by the generator coincide** on a family of candidates whose
agreements with the generator are pairwise more than `2 · disagree(f, g)` apart. -/
theorem ranking_iff_of_gap {ι : Type*} {w : X → ℝ} {D : Finset X} (hw : ∀ x ∈ D, 0 ≤ w x)
    {S : ι → X → Y} {f g : X → Y}
    (hgap : ∀ i j, i ≠ j →
      2 * disagreement w D f g < |agreement w D (S i) g - agreement w D (S j) g|)
    (i j : ι) :
    agreement w D (S i) g < agreement w D (S j) g ↔
      agreement w D (S i) f < agreement w D (S j) f := by
  by_cases hij : i = j
  · subst hij; simp
  have hδ : 0 ≤ disagreement w D f g := (abs_nonneg _).trans (abs_agreement_sub_le hw (S i) f g)
  have hg := hgap i j hij
  constructor
  · intro hlt
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hg
    exact agreement_lt_of_gap hw (by linarith)
  · intro hlt
    by_contra hge
    rcases (not_lt.mp hge).lt_or_eq with hgt | heq
    · rw [abs_of_pos (sub_pos.mpr hgt)] at hg
      exact absurd (agreement_lt_of_gap (S₁ := S i) (S₂ := S j) (g := g) hw (by linarith))
        (not_lt.mpr hlt.le)
    · rw [heq, sub_self, abs_zero] at hg
      linarith

/-! ### A ranking flip on XOR -/

/-- The XOR generator on the four canonical inputs. -/
def xorGen (b : Bool × Bool) : Bool := xor b.1 b.2

/-- A model that learned OR instead of XOR. It is wrong on the input `(1, 1)`. -/
def orModel (b : Bool × Bool) : Bool := b.1 || b.2

/-- Uniform weights: every input counts once. With these weights, agreement is a match rate. -/
def uniformWeight {X : Type*} (_ : X) : ℝ := 1

/-- Agreement on the image of an injective map is agreement of the composed functions. -/
theorem agreement_image {Z : Type*} [DecidableEq X] {e : Z → X} (he : Function.Injective e)
    (D : Finset Z) (f g : X → Y) :
    agreement uniformWeight (D.image e) f g = agreement uniformWeight D (f ∘ e) (g ∘ e) := by
  simp only [agreement, Finset.sum_image fun a _ b _ h => he h, uniformWeight, Function.comp]

/-- The agreement of two Boolean functions on the four canonical inputs with uniform weights,
written out as a sum of four indicators over `4`. -/
theorem agreement_canonical (f g : Bool × Bool → Bool) :
    agreement uniformWeight Finset.univ f g =
      ((if f (false, false) = g (false, false) then 1 else 0) +
        (if f (false, true) = g (false, true) then 1 else 0) +
        (if f (true, false) = g (true, false) then 1 else 0) +
        (if f (true, true) = g (true, true) then 1 else 0)) / 4 := by
  simp only [agreement, uniformWeight, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num
  ring

/-- **The ranking flips when the model is far from the generator.** Take a subcircuit computing
XOR and one computing OR. Against the XOR generator the XOR subcircuit wins, `1` to `3/4`.
Against the OR model the OR subcircuit wins, `1` to `3/4`. The model and the generator disagree on
a quarter of the inputs, and the gap is a quarter, below the `2 · 1/4` that
`agreement_lt_of_gap` asks for. -/
theorem ranking_flip :
    agreement uniformWeight Finset.univ orModel xorGen <
        agreement uniformWeight Finset.univ xorGen xorGen ∧
      agreement uniformWeight Finset.univ xorGen orModel <
        agreement uniformWeight Finset.univ orModel orModel ∧
      disagreement uniformWeight Finset.univ orModel xorGen = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [agreement_canonical, agreement_canonical]; norm_num [xorGen, orModel]
  · rw [agreement_canonical, agreement_canonical]; norm_num [xorGen, orModel]
  · simp only [disagreement, uniformWeight, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [xorGen, orModel]

/-- The hypothesis of `agreement_lt_of_gap` holds in a non-degenerate case. With the OR model as
`f` and the XOR generator as `g` (disagreement `1/4`), the XOR subcircuit beats the subcircuit
computing the negation of XOR by a gap of `1 > 2 · 1/4`. -/
theorem agreement_gap_sanity :
    agreement uniformWeight Finset.univ (fun b => !xorGen b) xorGen +
        2 * disagreement uniformWeight Finset.univ orModel xorGen <
      agreement uniformWeight Finset.univ xorGen xorGen := by
  rw [ranking_flip.2.2, agreement_canonical, agreement_canonical]
  norm_num [xorGen]

end WhichCircuit
