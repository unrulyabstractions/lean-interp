import LeanInterp.CompositionalAbstraction.Causal.CounterfactualQueries.Basic

/-!
# Counterfactual abstraction as a downward abstraction (Lorenz and Tull, Section 5.4)

The paper is Lorenz and Tull, arXiv:2602.16612.

* **Proposition 36.** A counterfactual abstraction is exactly a downward abstraction between the
  counterfactual query models whose query map is Equation (32):
  `π(Y_1 | S_1, ...) = π(Y_1) | π(S_1), ...` (`isCounterfactual_iff_downward`).
* **Corollary 37.** With non-empty cells, a counterfactual abstraction gives an upward abstraction
  between **concrete** counterfactual queries `Y_1 | s_1, ..., Y_m | s_m`, which fix the inputs to
  sharp states. Its map is Equation (33): `ω(π(Y_1) | s_1, ...) = Y_1 | τ ∘ s_1, ...`. We obtain
  it from Proposition 18 (`IsCounterfactual.toConcreteUpward`,
  `IsCounterfactual.toConcreteUpward_omega`), as the paper's alternative proof does.

Corollary 37 assumes that every cell `π(X)` is non-empty, beyond the paper. Without it, `π` need
not be injective on sets of variables and Equation (33) is not a function (finding 1 of
STATUS.md).
-/

namespace CompositionalAbstraction.Causal

open CategoryTheory MonoidalCategory CausalAbstraction OpenModel

universe u

section Alignment

variable {VL VH : Type u} {ValL : VL → Type u} {ValH : VH → Type u}

/-! ## Proposition 36 -/

variable [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValH X)]
  (A : CellAlignment ValL ValH) (L : FCM ValL) (H : FCM ValH)

/-- Consistency (15) for one counterfactual query, in `DStoch`, is Equation (31) at that query:
at every input `s`, the low-level answer pushed through `τ` equals the high-level answer at
`τ(s)`. -/
theorem cfConsistent_iff (m : ℕ) (S Y : Fin m → Set VH) :
    A.cfTypeAlignment.Consistent (L.cfModel.sem (A.cfQueryMap (CFQuery.mk m S Y)))
        (H.cfModel.sem (CFQuery.mk m S Y)) ↔
      ∀ s : ∀ j, Setting ValL (A.cellSet (S j)),
        (L.cfChannel (fun j ↦ A.cellSet (S j)) (fun j ↦ A.cellSet (Y j)) s).map (A.tauWorlds Y) =
          H.cfChannel S Y (A.tauWorlds S s) := by
  change (fun s ↦ (L.cfChannel (fun j ↦ A.cellSet (S j)) (fun j ↦ A.cellSet (Y j)) s).bind
      (fun w ↦ PMF.pure (A.tauWorlds Y w))) =
    (fun s ↦ (PMF.pure (A.tauWorlds S s)).bind (H.cfChannel S Y)) ↔ _
  simp only [PMF.pure_bind]
  exact funext_iff

/-- **Proposition 36, as consistency.** A cell alignment is a counterfactual abstraction
(Definition 35) exactly when every counterfactual query is consistent (Equation (15)) with its
image under Equation (32), in the Markov category `DStoch`. -/
theorem isCounterfactual_iff_consistent :
    IsCounterfactual A L H ↔ ∀ {X Y : CFType VH} (q : CFQuery X Y),
      A.cfTypeAlignment.Consistent (L.cfModel.sem (A.cfQueryMap q)) (H.cfModel.sem q) := by
  constructor
  · intro h X Y q
    cases q with
    | mk m S Y => exact (cfConsistent_iff A L H m S Y).2 (h m S Y)
  · intro h m S Y s
    exact (cfConsistent_iff A L H m S Y).1 (h (CFQuery.mk m S Y)) s

/-- **Proposition 36, forward direction.** A counterfactual abstraction is a downward abstraction
`(L, L3(E_L)) ⇄ (H, L3(E_H))` in `DStoch`, with query map Equation (32). -/
noncomputable def IsCounterfactual.toDownward (h : IsCounterfactual A L H) :
    DownwardAbstraction L.cfModel H.cfModel where
  toTypeAlignment := A.cfTypeAlignment
  queryMap := A.cfQueryMap
  consistent q := (isCounterfactual_iff_consistent A L H).1 h q

/-- **Proposition 36, both directions.** A cell alignment is a counterfactual abstraction exactly
when its type alignment on lists of variables (`π` and `τ` world by world) underlies a downward
abstraction between the counterfactual query models in `DStoch`. The query map is then
Equation (32), because there is only one counterfactual query between two lists
(`CFQuery`'s `Subsingleton` instance). -/
theorem isCounterfactual_iff_downward :
    IsCounterfactual A L H ↔
      ∃ D : DownwardAbstraction L.cfModel H.cfModel, D.toTypeAlignment = A.cfTypeAlignment := by
  constructor
  · intro h
    exact ⟨h.toDownward A L H, rfl⟩
  · rintro ⟨⟨ta, qm, cons⟩, hD⟩
    dsimp only at hD
    subst hD
    refine (isCounterfactual_iff_consistent A L H).2 fun q ↦ ?_
    have hq : qm q = A.cfQueryMap q := Subsingleton.elim (α := CFQuery _ _) _ _
    have := cons q
    rwa [hq] at this

/-! ## Corollary 37 -/

/-- Equation (31) in the form that Proposition 18 needs: a counterfactual query with its chosen
input, consistent with its image under Equation (32). -/
theorem IsCounterfactual.paramConsistent (h : IsCounterfactual A L H) {X Z Y : CFType VH}
    (q : CFParamQuery X Z Y) :
    L.cfParamModel.sem (A.cfParamQueryMap q) ≫ A.cfTypeAlignment.tau Y =
      (A.cfTypeAlignment.tau X ⊗ₘ A.cfTypeAlignment.tau Z) ≫ H.cfParamModel.sem q := by
  cases q with
  | mk m S Y E =>
    ext1 p
    change (L.cfChannel (fun j ↦ A.cellSet (S j)) (fun j ↦ A.cellSet (Y j)) p.2).bind
        (fun w ↦ PMF.pure (A.tauWorlds Y w)) =
      ((PMF.pure (A.tauWorlds E p.1)).bind fun a ↦ (PMF.pure (A.tauWorlds S p.2)).bind
        fun b ↦ PMF.pure (a, b)).bind (fun r ↦ H.cfChannel S Y r.2)
    simp only [PMF.pure_bind]
    exact h m S Y p.2

/-- A counterfactual abstraction as a downward abstraction between counterfactual queries with
chosen inputs: the input of Proposition 18. -/
noncomputable def IsCounterfactual.toParamDownward (h : IsCounterfactual A L H) :
    ParamDownwardAbstraction L.cfParamModel H.cfParamModel where
  toTypeAlignment := A.cfTypeAlignment
  queryMap := A.cfParamQueryMap
  consistent q := h.paramConsistent A L H q

/-- In `DStoch`, `τ` is surjective on sharp states (the hypothesis of Proposition 18): a sharp
state is an element (`DStoch.sharpStateEquiv`), and `τ` is surjective in every world. -/
theorem IsCounterfactual.surjectiveOnSharp (h : IsCounterfactual A L H) :
    (h.toParamDownward A L H).SurjectiveOnSharp := by
  intro Z sH
  obtain ⟨w, hw⟩ := A.tauWorlds_surjective Z.2 (DStoch.sharpStateEquiv _ sH)
  refine ⟨(DStoch.sharpStateEquiv _).symm w, ?_⟩
  rw [DStoch.sharpState_state_eq _ sH]
  ext1 ⟨⟩
  change (PMF.pure w).bind (fun v ↦ PMF.pure (A.tauWorlds Z.2 v)) =
    PMF.pure (DStoch.sharpStateEquiv _ sH)
  rw [PMF.pure_bind, hw]
  rfl

/-- With non-empty cells, the query map (32) is injective, because `π` is injective on sets of
variables. Proposition 18 needs this (see finding 1 in STATUS.md). -/
theorem IsCounterfactual.queryInjective (h : IsCounterfactual A L H)
    (hne : ∀ X, (A.cellOf X).Nonempty) : (h.toParamDownward A L H).QueryInjective := by
  intro X Y Z Z' q q' hq
  have hZ : A.cfTypeMap Z = A.cfTypeMap Z' := congrArg Sigma.fst hq
  have hZZ : Z = Z' := by
    obtain ⟨m, S⟩ := Z
    obtain ⟨m', S'⟩ := Z'
    obtain ⟨rfl, hS⟩ := Sigma.mk.inj_iff.1 hZ
    have : S = S' := funext fun j ↦ A.cellSet_injective hne (congrFun (eq_of_heq hS) j)
    rw [this]
  subst hZZ
  rw [CFParamQuery.eq (V := VH) q q']

/-- **Corollary 37.** A counterfactual abstraction with non-empty cells gives an upward abstraction
between the concrete counterfactual queries `Y_1 | s_1, ..., Y_m | s_m` of `L` and of `H`, in
`DStoch`. We obtain it from Proposition 18. The paper assumes surjective `τ`, which every cell
alignment has; we also assume non-empty cells, which make Equation (33) a function. -/
noncomputable def IsCounterfactual.toConcreteUpward (h : IsCounterfactual A L H)
    (hne : ∀ X, (A.cellOf X).Nonempty) :
    UpwardAbstraction L.cfParamModel.sharpModel H.cfParamModel.sharpModel :=
  (h.toParamDownward A L H).toUpward (h.surjectiveOnSharp A L H) (h.queryInjective A L H hne)

/-- **Equation (33).** The upward abstraction of Corollary 37 sends the concrete low-level query
`π(Y_1) | s_1, ..., π(Y_m) | s_m` to `Y_1 | τ ∘ s_1, ..., Y_m | τ ∘ s_m`. -/
theorem IsCounterfactual.toConcreteUpward_omega (h : IsCounterfactual A L H)
    (hne : ∀ X, (A.cellOf X).Nonempty) {X Y Z : CFType VH} (q : CFParamQuery X Z Y)
    (s : SharpState (cfObj ValL (A.cfTypeMap Z))) :
    (h.toConcreteUpward A L H hne).omega (X := X) (Y := Y)
        ⟨A.cfTypeMap Z, A.cfParamQueryMap q, s⟩ =
      some ⟨Z, q, (h.toParamDownward A L H).liftSharp s⟩ :=
  (h.toParamDownward A L H).toUpward_omega _ _ q s

end Alignment

end CompositionalAbstraction.Causal
