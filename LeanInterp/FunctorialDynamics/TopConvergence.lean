import LeanInterp.FunctorialDynamics.TypeNbhd

/-!
# Convergence recovers topological convergence

Wang, *Dynamical Systems as Functorial Realisations of Abstract Evolution Shapes*
(arXiv 2607.17455), Example 3.18.

Take a non-autonomous system `X : (ℕ, ≤) ⥤ Type`, a model space `M` with a topology, and
identifications `θ j : M ≅ X j`. An equilibrium `x∞ : M` is a point that every transition
carries to itself, once the stages are read through `θ`. The **topological neighbourhood filter**
of `x∞` consists of the stagewise neighbourhoods `U` such that, for some open set `O` around `x∞`,
every `θ j` maps `O` into `U j`.

The theorem `converges_iff_tendsto` says that a state `x` at time `i` converges to `x∞` in the
sense of Definition 3.17 exactly when, for every open `O` around `x∞`, the transported orbit
`θ j⁻¹ (f_{i,j} x)` lies in `O` from some time on. This is ordinary convergence of a sequence.

The coefficient category is `Type`, and the topology lives on `M`. Wang works in `Top`. In `Top`
the neighbourhoods are subspaces; here they are subsets, and the open sets of `M` supply the
topology. The statement and proof are otherwise the same.

## Main declarations

* `eqInvariant`: the invariant state of an equilibrium.
* `topNbhdFilter`: the topological neighbourhood filter (Equation 3.156).
* `converges_iff_tendsto` (Example 3.18): convergence is topological convergence.
-/

namespace LeanInterp.FunctorialDynamics

open CategoryTheory TypeSubobject

universe u

variable {X : ℕ ⥤ Type u} {M : Type u} [TopologicalSpace M] (θ : StateIdent X M) (xInf : M)

/-- **An equilibrium of a non-autonomous system in `Type`** (Equation 3.154 of Wang): the points
`θ j x∞` form an invariant state, provided every transition carries `θ i x∞` to `θ j x∞`. -/
def eqInvariant (hfix : ∀ i j (h : i ≤ j), X.map (homOfLE h) ((θ i).hom xInf) = (θ j).hom xInf) :
    InvariantSubsystem X :=
  pointInvariant (fun j => (θ j).hom xInf) fun α => hfix _ _ (leOfHom α)

variable (hfix : ∀ i j (h : i ≤ j), X.map (homOfLE h) ((θ i).hom xInf) = (θ j).hom xInf)

/-- **The topological neighbourhood filter of `x∞`** (Equation 3.156 of Wang): neighbourhoods
`U` for which some open `O ∋ x∞` is mapped into `U j` by every `θ j`. -/
def topNbhdFilter : NbhdFilter (eqInvariant θ xInf hfix) where
  sets := {U | ∃ O : Set M, IsOpen O ∧ xInf ∈ O ∧ ∀ j, ∀ m ∈ O, Mem (U.sub j) ((θ j).hom m)}
  nonempty := ⟨StagewiseNbhd.top _, Set.univ, isOpen_univ, trivial,
    fun j m _ => Subobject.top_factors _⟩
  upward := fun {U V} ⟨O, hO, hx, h⟩ hUV => ⟨O, hO, hx, fun j m hm => Mem.mono (hUV j) (h j m hm)⟩
  directed := by
    rintro U V ⟨O, hO, hx, hU⟩ ⟨O', hO', hx', hV⟩
    let W : StagewiseNbhd (eqInvariant θ xInf hfix) :=
      { sub := fun j => setSub ((θ j).hom '' (O ∩ O'))
        contains := fun j => (mem_setSub _ _).2 ⟨xInf, ⟨hx, hx'⟩, rfl⟩ }
    refine ⟨W, ⟨O ∩ O', hO.inter hO', ⟨hx, hx'⟩, fun j m hm => ?_⟩, ?_, ?_⟩
    · exact (mem_setSub _ _).2 ⟨m, hm, rfl⟩
    · intro j
      refine (setSub_le_iff _ _).2 ?_
      rintro _ ⟨m, hm, rfl⟩
      exact hU j m hm.1
    · intro j
      refine (setSub_le_iff _ _).2 ?_
      rintro _ ⟨m, hm, rfl⟩
      exact hV j m hm.2


/-- The cosieve on `i` of all evolutions `i → j` with `j ≥ N`: Wang's `R^i_N`. -/
def tailCosieve (i N : ℕ) : Cosieve i where
  mem {t} _ := N ≤ t
  closed β h := le_trans h (leOfHom β)

/-- **Example 3.18 of Wang: convergence is topological convergence.** A state `x0` at time `i`
converges to the equilibrium `x∞`, for the tail filter and the topological neighbourhood filter,
exactly when for every open `O` around `x∞` there is `N ≥ i` with `θ j⁻¹ (f_{i,j} x0) ∈ O` for
all `j ≥ N`. -/
theorem converges_iff_tendsto (i : ℕ) (x0 : X.obj i) :
    Converges tailFilterNat (topNbhdFilter θ xInf hfix) (pt x0) ↔
      ∀ O : Set M, IsOpen O → xInf ∈ O → ∃ N ≥ i, ∀ j (h : i ≤ j), N ≤ j →
        (θ j).inv (X.map (homOfLE h) x0) ∈ O := by
  constructor
  · intro hc O hO hx
    let U : StagewiseNbhd (eqInvariant θ xInf hfix) :=
      { sub := fun j => setSub ((θ j).hom '' O)
        contains := fun j => (mem_setSub _ _).2 ⟨xInf, hx, rfl⟩ }
    obtain ⟨R, ⟨N, hN⟩, hR⟩ := hc U ⟨O, hO, hx, fun j m hm => (mem_setSub _ _).2 ⟨m, hm, rfl⟩⟩
    refine ⟨max N i, le_max_right _ _, fun j h hj => ?_⟩
    have hα := hR (homOfLE h) (hN j h (le_trans (le_max_left _ _) hj))
    obtain ⟨m, hm, hmeq⟩ := (mem_setSub _ _).1
      ((factors_iff_forall_mem _ _).1 hα PUnit.unit)
    have hmeq' : (θ j).hom m = X.map (homOfLE h) x0 := hmeq
    have : (θ j).inv (X.map (homOfLE h) x0) = m := by
      rw [← hmeq']
      simp
    rw [this]
    exact hm
  · rintro h U ⟨O, hO, hx, hU⟩
    obtain ⟨N, -, hN⟩ := h O hO hx
    refine ⟨tailCosieve i N, ⟨N, fun j _ hj => hj⟩, fun {t} α hα => ?_⟩
    refine (factors_iff_forall_mem _ _).2 fun _ => ?_
    have hmem := hU t _ (hN t (leOfHom α) hα)
    have hα' : homOfLE (leOfHom α) = α := Subsingleton.elim _ _
    rw [hα'] at hmem
    have hback : (θ t).hom ((θ t).inv (X.map α x0)) = X.map α x0 := by simp
    rw [hback] at hmem
    exact hmem

end LeanInterp.FunctorialDynamics
