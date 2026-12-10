import LeanInterp.CompositionalAbstraction.Causal.CounterfactualQueries.Downward

/-!
# Q-τ consistency as an upward abstraction (Lorenz and Tull, arXiv:2602.16612, Corollary 38)

**Corollary 38.** For a collection `Q` of concrete high-level counterfactual queries, Q-τ
consistency holds exactly when `(π, τ)` with `ω` from Equation (33), restricted to `Q`, satisfies
the conditions of an upward abstraction onto `Q` (`qTauConsistent_iff_determinesUpwardOn`,
`DeterminesUpwardOn.toUpward`).

Like Corollary 37, we assume that every cell `π(X)` is non-empty, beyond the paper. Without it,
Equation (33) is not a function (finding 1 of STATUS.md).
-/

namespace CompositionalAbstraction.Causal

open CategoryTheory MonoidalCategory CausalAbstraction OpenModel

universe u

section Alignment

variable {VL VH : Type u} {ValL : VL → Type u} {ValH : VH → Type u}

variable [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValH X)]
  (A : CellAlignment ValL ValH) (L : FCM ValL) (H : FCM ValH)

/-! ## Corollary 38 -/

/-- `τ` applied to a low-level sharp state: the sharp state `τ ∘ s` of the high-level list. -/
noncomputable def CellAlignment.cfLiftSharp {Z : CFType VH}
    (s : SharpState (cfObj ValL (A.cfTypeMap Z))) :
    SharpState (cfObj ValH Z) :=
  haveI := DStoch.deterministic_ofFun (X := cfObj ValL (A.cfTypeMap Z)) (Y := cfObj ValH Z)
    (A.tauWorlds Z.2)
  s.push (DStoch.ofFun (A.tauWorlds Z.2))

omit [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValH X)] in
/-- Lifting the sharp state at `w` gives the sharp state at `τ(w)`. -/
theorem CellAlignment.cfLiftSharp_symm {Z : CFType VH}
    (w : ∀ j : Fin Z.1, Setting ValL (A.cellSet (Z.2 j))) :
    A.cfLiftSharp ((DStoch.sharpStateEquiv _).symm w) =
      (DStoch.sharpStateEquiv (cfObj ValH Z)).symm (A.tauWorlds Z.2 w) := by
  apply SharpState.ext
  ext1 ⟨⟩
  change (PMF.pure w).bind (fun v ↦ PMF.pure (A.tauWorlds Z.2 v)) = PMF.pure (A.tauWorlds Z.2 w)
  exact PMF.pure_bind _ _

/-- A concrete high-level counterfactual query `Y_1 | t_1, ..., Y_m | t_m`, read as a
`ConcreteCFQuery`: its worlds, intervened sets, read sets, and values. -/
noncomputable def cfConcrete {X Y : CFType VH}
    (r : (H.cfParamModel.sharpSignature).Query X Y) : ConcreteCFQuery ValH :=
  match X, Y, r with
  | _, _, ⟨_, .mk m S Y _, t⟩ => ⟨m, S, Y, DStoch.sharpStateEquiv _ t⟩

/-- The concrete high-level counterfactual queries that lie in the collection `Q`. -/
noncomputable def cfModelOn (Q : Set (ConcreteCFQuery ValH)) :=
  H.cfParamModel.sharpModel.restrict fun r ↦ cfConcrete H r ∈ Q

open Classical in
/-- **Equation (33), restricted to a collection `Q`.** The concrete low-level query
`π(Y_1) | s_1, ..., π(Y_m) | s_m` goes up to `Y_1 | τ ∘ s_1, ..., Y_m | τ ∘ s_m` when the latter
lies in `Q`; otherwise `ω` is undefined. -/
noncomputable def CellAlignment.cfOmegaOn (Q : Set (ConcreteCFQuery ValH)) {X Y : CFType VH}
    (r : (L.cfParamModel.sharpSignature).Query (A.cfTypeMap X) (A.cfTypeMap Y)) :
    Option ((H.cfParamModel.sharpSignature.restrict fun r ↦ cfConcrete H r ∈ Q).Query X Y) :=
  if h : ∃ (Z : CFType VH) (q : CFParamQuery X Z Y) (s : SharpState (cfObj ValL (A.cfTypeMap Z))),
      r = ⟨A.cfTypeMap Z, A.cfParamQueryMap q, s⟩ ∧
        cfConcrete H ⟨Z, q, A.cfLiftSharp s⟩ ∈ Q then
    some ⟨⟨h.choose, h.choose_spec.choose, A.cfLiftSharp h.choose_spec.choose_spec.choose⟩,
      h.choose_spec.choose_spec.choose_spec.2⟩
  else none

omit [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValH X)] in
/-- With non-empty cells, `π` is injective on lists of sets of variables. -/
theorem CellAlignment.cfTypeMap_injective (hne : ∀ X, (A.cellOf X).Nonempty) :
    Function.Injective A.cfTypeMap := by
  rintro ⟨m, S⟩ ⟨m', S'⟩ hZ
  obtain ⟨rfl, hS⟩ := Sigma.mk.inj_iff.1 hZ
  have : S = S' := funext fun j ↦ A.cellSet_injective hne (congrFun (eq_of_heq hS) j)
  rw [this]

/-- With non-empty cells, a concrete low-level query of the form `(π q, s)` determines `q` and
`s`. -/
theorem CellAlignment.cfSharp_inj (hne : ∀ X, (A.cellOf X).Nonempty) {X Y Z Z' : CFType VH}
    (q : CFParamQuery X Z Y) (q' : CFParamQuery X Z' Y)
    (s : SharpState (cfObj ValL (A.cfTypeMap Z))) (s' : SharpState (cfObj ValL (A.cfTypeMap Z')))
    (h : (⟨A.cfTypeMap Z, A.cfParamQueryMap q, s⟩ :
      (L.cfParamModel.sharpSignature).Query (A.cfTypeMap X) (A.cfTypeMap Y)) =
        ⟨A.cfTypeMap Z', A.cfParamQueryMap q', s'⟩) :
    (⟨Z, q, A.cfLiftSharp s⟩ : (H.cfParamModel.sharpSignature).Query X Y) =
      ⟨Z', q', A.cfLiftSharp s'⟩ := by
  have hZ : Z = Z' := A.cfTypeMap_injective hne (congrArg Sigma.fst h)
  subst hZ
  rw [CFParamQuery.eq (V := VH) q q']
  obtain ⟨-, hrest⟩ := Sigma.mk.inj_iff.1 h
  rw [(Prod.mk.inj (eq_of_heq hrest)).2]

/-- Whenever the restricted `ω` is defined, its input is some `(π q, s)` and its output is
`(q, τ ∘ s)`. -/
theorem CellAlignment.cfOmegaOn_eq_some {Q : Set (ConcreteCFQuery ValH)} {X Y : CFType VH}
    {r : (L.cfParamModel.sharpSignature).Query (A.cfTypeMap X) (A.cfTypeMap Y)}
    {rH : (H.cfParamModel.sharpSignature.restrict fun r ↦ cfConcrete H r ∈ Q).Query X Y}
    (h : A.cfOmegaOn L H Q r = some rH) :
    ∃ (Z : CFType VH) (q : CFParamQuery X Z Y) (s : SharpState (cfObj ValL (A.cfTypeMap Z))),
      r = ⟨A.cfTypeMap Z, A.cfParamQueryMap q, s⟩ ∧ rH.val = ⟨Z, q, A.cfLiftSharp s⟩ := by
  unfold CellAlignment.cfOmegaOn at h
  split_ifs at h with hex
  refine ⟨hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose,
    hex.choose_spec.choose_spec.choose_spec.1, ?_⟩
  rw [← Option.some_inj.1 h]

/-- With non-empty cells, the restricted `ω` is defined at `(π q, s)` whenever `(q, τ ∘ s)` lies
in `Q`, and its value is `(q, τ ∘ s)`: Equation (33). -/
theorem CellAlignment.cfOmegaOn_apply (hne : ∀ X, (A.cellOf X).Nonempty)
    {Q : Set (ConcreteCFQuery ValH)} {X Y Z : CFType VH} (q : CFParamQuery X Z Y)
    (s : SharpState (cfObj ValL (A.cfTypeMap Z)))
    (hmem : cfConcrete H ⟨Z, q, A.cfLiftSharp s⟩ ∈ Q) :
    A.cfOmegaOn L H Q (X := X) (Y := Y) ⟨A.cfTypeMap Z, A.cfParamQueryMap q, s⟩ =
      some ⟨⟨Z, q, A.cfLiftSharp s⟩, hmem⟩ := by
  have hex : ∃ (Z' : CFType VH) (q' : CFParamQuery X Z' Y)
      (s' : SharpState (cfObj ValL (A.cfTypeMap Z'))),
      (⟨A.cfTypeMap Z, A.cfParamQueryMap q, s⟩ :
        (L.cfParamModel.sharpSignature).Query (A.cfTypeMap X) (A.cfTypeMap Y)) =
          ⟨A.cfTypeMap Z', A.cfParamQueryMap q', s'⟩ ∧
        cfConcrete H ⟨Z', q', A.cfLiftSharp s'⟩ ∈ Q := ⟨Z, q, s, rfl, hmem⟩
  obtain ⟨r, hr⟩ : ∃ r, A.cfOmegaOn L H Q (X := X) (Y := Y)
      ⟨A.cfTypeMap Z, A.cfParamQueryMap q, s⟩ = some r := by
    unfold CellAlignment.cfOmegaOn
    split_ifs with h
    · exact ⟨_, rfl⟩
    · exact absurd hex h
  obtain ⟨Z', q', s', hp, hrH⟩ := A.cfOmegaOn_eq_some L H hr
  rw [hr]
  congr 1
  apply Subtype.ext
  rw [hrH]
  exact (A.cfSharp_inj L H hne q q' s s' hp).symm

/-- Consistency of a concrete counterfactual query `(π q, s)` with `(q, τ ∘ s)`, in `DStoch`, is
Equation (34) at the element `w` of the sharp state `s`. -/
theorem cfSharpConsistent_iff (m : ℕ) (S Y : Fin m → Set VH) (E : Fin 0 → Set VH)
    (w : ∀ j : Fin m, Setting ValL (A.cellSet (S j))) :
    A.cfTypeAlignment.Consistent
        (L.cfParamModel.sharpModel.sem (X := A.cfTypeMap ⟨0, E⟩) (Y := A.cfTypeMap ⟨m, Y⟩)
          ⟨A.cfTypeMap ⟨m, S⟩, A.cfParamQueryMap (CFParamQuery.mk m S Y E),
            (DStoch.sharpStateEquiv _).symm w⟩)
        (H.cfParamModel.sharpModel.sem
          ⟨⟨m, S⟩, CFParamQuery.mk m S Y E, A.cfLiftSharp ((DStoch.sharpStateEquiv _).symm w)⟩) ↔
      (L.cfChannel (fun j ↦ A.cellSet (S j)) (fun j ↦ A.cellSet (Y j)) w).map (A.tauWorlds Y) =
        H.cfChannel S Y (A.tauWorlds S w) := by
  rw [A.cfLiftSharp_symm]
  unfold TypeAlignment.Consistent
  change (fun x ↦ ((PMF.pure (x, PUnit.unit)).bind (fun y ↦ ((PMF.pure w).bind
      (fun b ↦ PMF.pure (y.1, b))).bind (fun r ↦ L.cfChannel (fun j ↦ A.cellSet (S j))
        (fun j ↦ A.cellSet (Y j)) r.2))).bind (fun v ↦ PMF.pure (A.tauWorlds Y v))) =
    (fun x ↦ (PMF.pure (A.tauWorlds E x)).bind (fun y ↦ (PMF.pure (y, PUnit.unit)).bind
      (fun z ↦ ((PMF.pure (A.tauWorlds S w)).bind (fun b ↦ PMF.pure (z.1, b))).bind
        (fun r ↦ H.cfChannel S Y r.2)))) ↔ _
  simp only [PMF.pure_bind]
  constructor
  · intro h
    exact congrFun h fun j ↦ j.elim0
  · intro h
    funext x
    exact h

omit [∀ X, Nonempty (ValL X)] in
/-- The concrete high-level query `Y_1 | τ ∘ s_1, ..., Y_m | τ ∘ s_m`, read as a `ConcreteCFQuery`,
has the values `τ(w)`, where `w` is the element of the sharp state `s`. -/
theorem cfConcrete_lift (m : ℕ) (S Y : Fin m → Set VH) (E : Fin 0 → Set VH)
    (w : ∀ j : Fin m, Setting ValL (A.cellSet (S j))) :
    cfConcrete H (⟨⟨m, S⟩, CFParamQuery.mk m S Y E,
      A.cfLiftSharp ((DStoch.sharpStateEquiv (cfObj ValL (A.cfTypeMap ⟨m, S⟩))).symm w)⟩ :
        (H.cfParamModel.sharpSignature).Query ⟨0, E⟩ ⟨m, Y⟩) =
      ⟨m, S, Y, A.tauWorlds S w⟩ := by
  change (⟨m, S, Y, DStoch.sharpStateEquiv _
    (A.cfLiftSharp ((DStoch.sharpStateEquiv (cfObj ValL (A.cfTypeMap ⟨m, S⟩))).symm w))⟩ :
      ConcreteCFQuery ValH) = _
  rw [A.cfLiftSharp_symm, Equiv.apply_symm_apply]

/-- **The data of Corollary 38 determines an upward abstraction.** The type alignment of
Proposition 36 and the restricted map `ω` of Equation (33) satisfy the two conditions of
Definition 16 towards the queries in `Q`: `ω` is surjective, and consistent where defined. -/
structure DeterminesUpwardOn (Q : Set (ConcreteCFQuery ValH)) : Prop where
  /-- Every concrete high-level query in `Q` is reached by `ω`. -/
  surjective : ∀ {X Y : CFType VH}
    (rH : (H.cfParamModel.sharpSignature.restrict fun r ↦ cfConcrete H r ∈ Q).Query X Y),
    ∃ r, A.cfOmegaOn L H Q r = some rH
  /-- Each pair `(r, ω r)` is consistent (Equation (34)). -/
  consistent : ∀ {X Y : CFType VH}
    (r : (L.cfParamModel.sharpSignature).Query (A.cfTypeMap X) (A.cfTypeMap Y))
    (rH : (H.cfParamModel.sharpSignature.restrict fun r ↦ cfConcrete H r ∈ Q).Query X Y),
    A.cfOmegaOn L H Q r = some rH →
      A.cfTypeAlignment.Consistent (L.cfParamModel.sharpModel.sem r) ((cfModelOn H Q).sem rH)

/-- The upward abstraction `(L, L3(E_L)) ⇄ (H, Q)` that the data determines, with `ω` given by
Equation (33). -/
noncomputable def DeterminesUpwardOn.toUpward {Q : Set (ConcreteCFQuery ValH)}
    (h : DeterminesUpwardOn A L H Q) :
    UpwardAbstraction L.cfParamModel.sharpModel (cfModelOn H Q) where
  toTypeAlignment := A.cfTypeAlignment
  omega := A.cfOmegaOn L H Q
  omega_surjective := h.surjective
  consistent := h.consistent

/-- **Corollary 38.** Assume every cell is non-empty. The FCMs `L` and `H` are Q-τ consistent for
a collection `Q` of concrete high-level counterfactual queries exactly when the data `(π, τ)`,
with `ω` given by Equation (33), determines an upward abstraction `(L, L3(E_L)) ⇄ (H, Q)`.
Non-empty cells go beyond the paper: they make Equation (33) a function. -/
theorem qTauConsistent_iff_determinesUpwardOn (hne : ∀ X, (A.cellOf X).Nonempty)
    (Q : Set (ConcreteCFQuery ValH)) :
    QTauConsistent A L H Q ↔ DeterminesUpwardOn A L H Q := by
  constructor
  · intro hQ
    refine ⟨fun {X Y} rH ↦ ?_, fun {X Y} r rH hr ↦ ?_⟩
    · obtain ⟨⟨Z, q, t⟩, hmem⟩ := rH
      obtain ⟨w, hw⟩ := A.tauWorlds_surjective Z.2 (DStoch.sharpStateEquiv _ t)
      have hlift : A.cfLiftSharp ((DStoch.sharpStateEquiv _).symm w) = t := by
        exact (A.cfLiftSharp_symm w).trans ((congrArg _ hw).trans (Equiv.symm_apply_apply _ t))
      refine ⟨⟨A.cfTypeMap Z, A.cfParamQueryMap q, (DStoch.sharpStateEquiv _).symm w⟩, ?_⟩
      have hmem' : cfConcrete H ⟨Z, q, A.cfLiftSharp ((DStoch.sharpStateEquiv _).symm w)⟩ ∈ Q := by
        rw [hlift]; exact hmem
      refine (A.cfOmegaOn_apply L H hne q _ hmem').trans (congrArg some (Subtype.ext ?_))
      simp only [hlift]
      rfl
    · obtain ⟨Z, q, s, rfl, hrH⟩ := A.cfOmegaOn_eq_some L H hr
      obtain ⟨rH, hmem⟩ := rH
      dsimp only at hrH
      subst hrH
      obtain ⟨w, rfl⟩ := (DStoch.sharpStateEquiv _).symm.surjective s
      cases q with
      | mk m S Y E =>
        refine (cfSharpConsistent_iff A L H m S Y E w).2 ?_
        have hmem' : (⟨m, S, Y, A.tauWorlds S w⟩ : ConcreteCFQuery ValH) ∈ Q :=
          cast (congrArg (· ∈ Q) (cfConcrete_lift A H m S Y E w)) hmem
        exact hQ _ hmem' w rfl
  · intro hD q hq s hs
    obtain ⟨m, S, Y, t⟩ := q
    dsimp only at hs ⊢
    have hq' : (⟨m, S, Y, A.tauWorlds S s⟩ : ConcreteCFQuery ValH) ∈ Q := by
      have : (⟨m, S, Y, A.tauWorlds S s⟩ : ConcreteCFQuery ValH) = ⟨m, S, Y, t⟩ :=
        congrArg _ hs
      rw [this]
      exact hq
    have hmem : cfConcrete H (⟨⟨m, S⟩, CFParamQuery.mk m S Y Fin.elim0,
        A.cfLiftSharp ((DStoch.sharpStateEquiv (cfObj ValL (A.cfTypeMap ⟨m, S⟩))).symm s)⟩ :
          (H.cfParamModel.sharpSignature).Query ⟨0, Fin.elim0⟩ ⟨m, Y⟩) ∈ Q :=
      cast (congrArg (· ∈ Q) (cfConcrete_lift A H m S Y Fin.elim0 s)).symm hq'
    have hc := hD.consistent _ _
      (A.cfOmegaOn_apply L H hne (CFParamQuery.mk m S Y Fin.elim0) _ hmem)
    rw [← hs]
    exact (cfSharpConsistent_iff A L H m S Y Fin.elim0 s).1 hc

end Alignment

end CompositionalAbstraction.Causal
