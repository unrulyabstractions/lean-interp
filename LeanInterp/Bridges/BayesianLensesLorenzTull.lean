import LeanInterp.BayesianLenses.Deterministic
import LeanInterp.BayesianLenses.Examples
import LeanInterp.CompositionalAbstraction.Abstraction.Basic
import LeanInterp.CompositionalAbstraction.Semantics.FStoch

/-!
# Bridge: abstraction commutes with Bayesian inference (Smithe and Lorenz–Tull)

Lorenz and Tull (*Causal and Compositional Abstraction*, Definitions 14 and 15, Equation (15))
call a low-level channel `fL` and a high-level channel `fH` **consistent** when answering low and
then abstracting equals abstracting and then answering high:

`fL ≫ τ_Y = τ_X ≫ fH`.

Both sides are channels from the low-level cause to the high-level effect `Y`. They are the
same channel, so they have the same Bayesian inversions up to almost-equality. Smithe's theorem
(Bayesian updates compose optically) splits each inversion into two steps. This gives a statement
that neither paper makes.

**Abstraction commutes with inference.** Fix a prior `π` on the low-level cause. Observe a
high-level effect `y`.

* Route one. Invert the high-level channel `fH` at the abstracted prior `τ_X ∘ π`. This gives a
  belief about the high-level cause. Then pull that belief back to the low level by inverting
  `τ_X`, which conditions `π` on the fibre of each high-level value.
* Route two. Invert `τ_Y` at the low-level output `fL ∘ π`, which conditions on the fibre of `y`.
  Then invert `fL` at `π`.

Both routes give the same belief about the low-level cause, wherever `y` can happen.

* `Bridges.BayesianLensesLorenzTull.bayes_square`: the statement for four channels with a commuting
  square.
* `TypeAlignment.Consistent.bayes_square`: the same for a Lorenz–Tull type alignment and a
  consistent pair of morphisms (Equation (15)).
* `Bridges.BayesianLensesLorenzTull.noisy_not_square`: a non-degenerate instance.
  A noisy channel on `Bool` commutes with negation.

**What each paper adds.** Lorenz and Tull ask only that the square commute. Their abstraction maps
`τ` are deterministic, so each inversion of `τ` is a conditioning on a fibre, the set of low-level
values with one abstract image (`BayesianLenses.bayesInverse_ofFun_apply`). Smithe's theorem adds
that the square survives inversion, in the opposite order. `bayes_square` itself holds for any
channels `τ`, deterministic or not.
-/

noncomputable section

namespace Bridges.BayesianLensesLorenzTull

open CategoryTheory LeanInterp BayesianLenses CompositionalAbstraction

universe u

/-- **Abstraction commutes with inference** (Smithe Theorem 5.2 applied to a Lorenz–Tull square).
Let `fL ≫ τY = τX ≫ fH`. Then the two-step inversion through the high-level channel and the
two-step inversion through the low-level channel are almost-equal, with respect to the
distribution of the high-level effect. -/
theorem bayes_square {LX LY HX HY : DStoch.{u}} (fL : LX ⟶ LY) (fH : HX ⟶ HY) (τX : LX ⟶ HX)
    (τY : LY ⟶ HY) (h : fL ≫ τY = τX ≫ fH) (π : PMF LX) :
    AlmostEq ((π.bind τX).bind fH)
      (bayesInverse fH (π.bind τX) ≫ bayesInverse τX π)
      (bayesInverse τY (π.bind fL) ≫ bayesInverse fL π) := by
  have key := bayesInverse_comp τX fH π
  have key' := bayesInverse_comp fL τY π
  rw [h] at key'
  rw [bind_comp] at key key'
  exact (key.symm.trans key')

/-- **A consistent pair of morphisms.** For a Lorenz–Tull type alignment `A` in `DStoch` and a
low-level morphism `fL` consistent with a high-level morphism `fH` (Equation (15)), abstraction
commutes with inference. -/
theorem _root_.CompositionalAbstraction.TypeAlignment.Consistent.bayes_square
    {TL TH : Type*} {objL : TL → DStoch.{u}} {objH : TH → DStoch.{u}}
    {A : TypeAlignment objL objH} {X Y : TH}
    {fL : objL (A.typeMap X) ⟶ objL (A.typeMap Y)} {fH : objH X ⟶ objH Y}
    (h : A.Consistent fL fH) (π : PMF (objL (A.typeMap X))) :
    AlmostEq ((π.bind (A.tau X)).bind fH)
      (bayesInverse fH (π.bind (A.tau X)) ≫ bayesInverse (A.tau X) π)
      (bayesInverse (A.tau Y) (π.bind fL) ≫ bayesInverse fL π) :=
  Bridges.BayesianLensesLorenzTull.bayes_square fL fH (A.tau X) (A.tau Y) h π

/-! ### A non-degenerate instance -/

/-- **The noisy channel commutes with negation.** The square `noisy ≫ not = not ≫ noisy` is a
consistent pair in the sense of Equation (15), with `τ` the negation on both sides. Negation is a
bijection, so this square is an isomorphism of models and not a lossy coarse-graining. It is a
case where the hypothesis of
`bayes_square` holds and the posteriors are not trivial (`noisy_posterior`). -/
theorem noisy_not_square :
    noisy ≫ DStoch.ofFun (X := boolObj) (Y := boolObj) not =
      DStoch.ofFun (X := boolObj) (Y := boolObj) not ≫ noisy := by
  ext x y
  rw [DStoch.comp_ofFun_apply, DStoch.ofFun_comp_apply, PMF.map_apply]
  rw [tsum_eq_single (!y)]
  · cases x <;> cases y <;> rw [noisy_apply, noisy_apply] <;> simp
  · intro b hb
    have : y ≠ !b := fun h => hb (by rw [h]; simp)
    simp [this]

/-- Abstraction commutes with inference for the noisy channel, with the fair prior. -/
theorem noisy_bayes_square :
    AlmostEq ((fairPrior.bind (DStoch.ofFun (X := boolObj) (Y := boolObj) not)).bind noisy)
      (bayesInverse noisy (fairPrior.bind (DStoch.ofFun (X := boolObj) (Y := boolObj) not)) ≫
        bayesInverse (DStoch.ofFun (X := boolObj) (Y := boolObj) not) fairPrior)
      (bayesInverse (DStoch.ofFun (X := boolObj) (Y := boolObj) not) (fairPrior.bind noisy) ≫
        bayesInverse noisy fairPrior) :=
  bayes_square noisy noisy (DStoch.ofFun not) (DStoch.ofFun not) noisy_not_square fairPrior

end Bridges.BayesianLensesLorenzTull
