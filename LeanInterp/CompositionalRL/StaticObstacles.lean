import LeanInterp.CompositionalRL.Subprocess
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone

/-!
# Static obstacles (Section 3.1, Example 1, Proposition 24)

Paper: Bakirtzis, Savvas, Topcu, arXiv 2208.13687, Example 1 and Proposition 24.

Puncture an MDP `M` along two sets of obstacles `O₁` and `O₂`. Proposition 24 says that the
square
`M°₁₂ → M°₁`, `M°₁₂ → M°₂`, `M°₁ → M`, `M°₂ → M`
is both a pullback and a pushout.

* **Pullback half: proved, in the strongest sense.** The square is a limit cone in `CMDP`. No
  conditional independence is needed, because the maps into `M` are injective (see
  `condIndep_of_injective`). We do not need the obstacles to be disjoint.
* **Pushout half: false.** The square is not a pushout in general. An action that can reach both
  obstacles is not an action of `M°₁` or of `M°₂`, so it is not in the union of the two pieces.
  The proof says "the reasoning for the pushout is analogous", and the claim fails exactly here.
  The counterexample is in `Examples.lean`.

Main declarations:

* `CMDP.punctureUnionFst`, `CMDP.punctureUnionSnd`: the maps `M°₁₂ → M°₁` and `M°₁₂ → M°₂`.
* `CMDP.punctureUnionIsLimit`: **Proposition 24, pullback half.**
-/

open CategoryTheory CategoryTheory.Limits

universe u

namespace LeanInterp.CompositionalRL

namespace CMDP

variable (N : CMDP.{u}) (O₁ O₂ : Set N.S)

/-- The map `M°₁₂ → M°₁`: a state that avoids `O₁ ∪ O₂` avoids `O₁`. -/
noncomputable def punctureUnionFst : puncture N (O₁ ∪ O₂) ⟶ puncture N O₁ :=
  subLift N O₁ᶜ (punctureIncl N (O₁ ∪ O₂)) (by
    rintro _ ⟨s, rfl⟩ h
    exact s.property (Or.inl h))

/-- The map `M°₁₂ → M°₂`. -/
noncomputable def punctureUnionSnd : puncture N (O₁ ∪ O₂) ⟶ puncture N O₂ :=
  subLift N O₂ᶜ (punctureIncl N (O₁ ∪ O₂)) (by
    rintro _ ⟨s, rfl⟩ h
    exact s.property (Or.inr h))

/-- The first map into `M°₁` followed by its inclusion is the inclusion of `M°₁₂`. -/
theorem punctureUnionFst_incl :
    punctureUnionFst N O₁ O₂ ≫ punctureIncl N O₁ = punctureIncl N (O₁ ∪ O₂) :=
  subLift_comp N _ _ _

/-- The second map into `M°₂` followed by its inclusion is the inclusion of `M°₁₂`. -/
theorem punctureUnionSnd_incl :
    punctureUnionSnd N O₁ O₂ ≫ punctureIncl N O₂ = punctureIncl N (O₁ ∪ O₂) :=
  subLift_comp N _ _ _

/-- The square of Proposition 24 commutes. -/
theorem punctureUnion_condition :
    punctureUnionFst N O₁ O₂ ≫ punctureIncl N O₁ = punctureUnionSnd N O₁ O₂ ≫ punctureIncl N O₂ :=
  (punctureUnionFst_incl N O₁ O₂).trans (punctureUnionSnd_incl N O₁ O₂).symm

variable {N O₁ O₂}

/-- The states of a commuting pair into `M°₁` and `M°₂` avoid both obstacle sets. -/
theorem range_subset_union (s : PullbackCone (punctureIncl N O₁)
    (punctureIncl N O₂)) : Set.range (s.fst ≫ punctureIncl N O₁).onState ⊆ (O₁ ∪ O₂)ᶜ := by
  rintro _ ⟨t, rfl⟩ h
  rcases h with h | h
  · exact (s.fst.onState t).property h
  · have e : (s.fst.onState t).val = (s.snd.onState t).val :=
      congrArg (fun k => k.onState t) s.condition
    exact (s.snd.onState t).property (e ▸ h)

/-- The factorization of a commuting pair through `M°₁₂`. -/
noncomputable def punctureUnionLift (s : PullbackCone (punctureIncl N O₁) (punctureIncl N O₂)) :
    s.pt ⟶ puncture N (O₁ ∪ O₂) :=
  subLift N (O₁ ∪ O₂)ᶜ (s.fst ≫ punctureIncl N O₁) (range_subset_union s)

/-- The lift followed by the inclusion of `M°₁₂` is the given morphism into `M`. -/
theorem punctureUnionLift_incl (s : PullbackCone (punctureIncl N O₁) (punctureIncl N O₂)) :
    punctureUnionLift s ≫ punctureIncl N (O₁ ∪ O₂) = s.fst ≫ punctureIncl N O₁ :=
  subLift_comp N _ _ _

/-- **Proposition 24, pullback half.** `M°₁₂` is the pullback of `M°₁ → M ← M°₂`, in the full
categorical sense: every commuting pair of morphisms factors through it, uniquely. -/
noncomputable def punctureUnionIsLimit :
    IsLimit (PullbackCone.mk (punctureUnionFst N O₁ O₂) (punctureUnionSnd N O₁ O₂)
      (punctureUnion_condition N O₁ O₂)) :=
  PullbackCone.IsLimit.mk _ punctureUnionLift
    (fun s => subIncl_cancel (by
      rw [Category.assoc]
      exact (congrArg (fun k => (punctureUnionLift s) ≫ k) (punctureUnionFst_incl N O₁ O₂)).trans
        (punctureUnionLift_incl s)))
    (fun s => subIncl_cancel (by
      rw [Category.assoc]
      exact (congrArg (fun k => (punctureUnionLift s) ≫ k) (punctureUnionSnd_incl N O₁ O₂)).trans
        ((punctureUnionLift_incl s).trans s.condition)))
    (fun s k hk₁ _ => subIncl_cancel (by
      have h : k ≫ punctureIncl N (O₁ ∪ O₂) = s.fst ≫ punctureIncl N O₁ := by
        rw [← punctureUnionFst_incl N O₁ O₂, ← Category.assoc, hk₁]
      exact h.trans (punctureUnionLift_incl s).symm))

end CMDP

end LeanInterp.CompositionalRL
