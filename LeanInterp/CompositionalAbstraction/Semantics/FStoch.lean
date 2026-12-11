import LeanInterp.Common.DStoch
import LeanInterp.CompositionalAbstraction.Semantics

/-!
# Discrete stochastic maps form a Markov category (Lorenz and Tull, Example 3)

The paper's main semantics category for probabilistic causal models is `FStoch` (Example 3). Its
objects are finite sets. A morphism `f : X → Y` is a **probability channel**: for each input
`x` it gives a probability distribution `f(- | x)` over `Y`. Channels compose by summing over the
middle value, `(g ∘ f)(z | x) = Σ_y g(z | y) f(y | x)`, and they run side by side as independent
channels, `(f ⊗ g)(w, z | x, y) = f(w | x) g(z | y)`.

The category itself is shared with other formalizations, so it lives in
`LeanInterp/Common/DStoch.lean` as `LeanInterp.DStoch`: types with channels `X → PMF Y`, the
Kleisli category of `PMF`. The paper's `FStoch` is its full subcategory on finite types. No
result we formalize uses finiteness, so we state every result for `DStoch`.

This file makes the shared category available under its Lorenz–Tull name
`CompositionalAbstraction.DStoch`, with every lemma name, and adds the one fact that needs the
paper's own notion of a sharp state.

## Main declarations

* `CompositionalAbstraction.DStoch`: the shared `LeanInterp.DStoch`, under the name used in this
  formalization. All of its lemmas are available as `CompositionalAbstraction.DStoch.*`.
* `DStoch.instMarkov`: `DStoch` is a `MarkovCategory` (Definition 2).
* `DStoch.deterministic_iff`: a channel is deterministic (Equation (2)) exactly when it comes from
  a function, as Example 3 states.
* `DStoch.sharpStateEquiv`: sharp states of `X` (Equation (3)) are the elements of `X`.
* `DStoch.epi_ofFun_iff`: a function channel is epic exactly when the function is surjective.
-/

namespace CompositionalAbstraction

/- The category `DStoch` of discrete stochastic maps (Example 3) is the shared
`LeanInterp.DStoch`. -/
export LeanInterp (DStoch)

namespace DStoch

/- Every declaration of the shared category, under its Lorenz–Tull name. -/
export LeanInterp.DStoch (of carrier hom_ext comp_apply id_apply comp_apply_apply ofKernel
  ofKernel_apply ofFun ofFun_apply ofFun_comp ofFun_id isoOfEquiv isoOfEquiv_hom isoOfEquiv_inv
  prodPMF prodPMF_bind_comm tensorHom_apply whiskerLeft_apply whiskerRight_apply
  associator_hom_apply associator_inv_apply leftUnitor_hom_apply leftUnitor_inv_apply
  rightUnitor_hom_apply rightUnitor_inv_apply braiding_hom_apply copyDiscardComon copy_apply_aux
  discard_apply_aux instCopyDiscard copy_apply discard_apply instMarkov ofPMF ofPMF_apply
  stateEquiv ofPMF_comp ofPMF_comp_ofFun ofPMF_pure comp_ofFun_apply ofFun_comp_apply
  eq_pure_of_support_eq pure_injective ofFun_injective deterministic_ofFun
  exists_eq_pure_of_deterministic deterministic_iff epi_ofFun_iff iterate iterate_zero
  iterate_succ iterate_add iterate_succ' iterate_mul_le reachProb iterate_apply_le_reachProb
  reachProb_le_one reachProb_self reachProb_mul_le IsLumpable exists_coarse_iff_isLumpable
  coarse_unique)

open CategoryTheory MonoidalCategory

universe u

noncomputable section

/-- **Example 3, sharp states.** A sharp state of `X` (Equation (3)), that is a deterministic
channel from the one-point set, is a point distribution `δ_x`. So sharp states of `X` are exactly
the elements of `X`. -/
def sharpStateEquiv (X : DStoch.{u}) : SharpState X ≃ X where
  toFun s := Classical.choose
    (@exists_eq_pure_of_deterministic _ _ s.state s.deterministic PUnit.unit)
  invFun x := ⟨ofFun fun _ ↦ x, inferInstance⟩
  left_inv s := by
    obtain ⟨state, det⟩ := s
    have h := Classical.choose_spec (@exists_eq_pure_of_deterministic _ _ state det PUnit.unit)
    simp only [SharpState.mk.injEq]
    ext1 ⟨⟩
    exact h.symm
  right_inv x := by
    have h := Classical.choose_spec
      (@exists_eq_pure_of_deterministic _ _ (ofFun fun _ : PUnit ↦ x) inferInstance PUnit.unit)
    exact (pure_injective h).symm

/-- The state of the sharp state at `x` is the point distribution at `x`. -/
@[simp] theorem sharpStateEquiv_symm_state (X : DStoch.{u}) (x : X) :
    ((sharpStateEquiv X).symm x).state = ofFun fun _ ↦ x := rfl

/-- Every sharp state is the point distribution at its element. -/
theorem sharpState_state_eq (X : DStoch.{u}) (s : SharpState X) :
    s.state = ofFun fun _ ↦ sharpStateEquiv X s := by
  conv_lhs => rw [← (sharpStateEquiv X).symm_apply_apply s]
  rfl

end

end DStoch

end CompositionalAbstraction
