import LeanInterp.CompositionalAbstraction.Abstraction.Basic

/-!
# Upward abstractions as spans of downward abstractions (Lorenz and Tull, Appendix F.1)

The paper is Lorenz and Tull, arXiv:2602.16612.

Proposition 78 says that an upward abstraction is the same as a pair of downward abstractions
into a common middle model. The middle model has the high-level types. Its queries are the
low-level queries on which `ω` is defined, and each is answered by the high-level answer to its
image under `ω`.

## Main declarations

* `UpwardAbstraction.spanMiddle`, `UpwardAbstraction.middleQuery`, `UpwardAbstraction.middleSem`:
  the middle model.
* `UpwardAbstraction.toSpanLower`: the downward abstraction from the low-level model, with an
  injective query map.
* `UpwardAbstraction.toSpanUpper`, `UpwardAbstraction.toSpanUpperDownward`: the strict downward
  abstraction from the high-level model, with a surjective query map.
* `UpwardAbstraction.ofSpan`: the converse, from such a pair back to an upward abstraction.
-/

namespace CompositionalAbstraction

open CategoryTheory MonoidalCategory

universe w₁ w₂ w₃ w₄ w₅ w₆ v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]

variable {QL : QuerySignature.{w₁, w₂}} {QH : QuerySignature.{w₅, w₆}}

namespace UpwardAbstraction

variable {ML : QueryModel QL C} {MH : QueryModel QH C}

/-! ### Upward abstractions as pairs of downward abstractions (Proposition 78) -/

/-- The middle model of Proposition 78. Its types are the high-level types and its objects are
the high-level objects; its queries are given by `QM` with answers `semM`. -/
def spanMiddle (MH : QueryModel QH C) (QM : QH.Ty → QH.Ty → Type w₄)
    (semM : ∀ {X Y : QH.Ty}, QM X Y → (MH.obj X ⟶ MH.obj Y)) :
    QueryModel (⟨QH.Ty, QM⟩ : QuerySignature) C :=
  ⟨MH.obj, semM⟩

/-- The middle queries built from an upward abstraction: the low-level queries on which `ω` is
defined. -/
def middleQuery (U : UpwardAbstraction ML MH) (X Y : QH.Ty) : Type w₂ :=
  {qL : QL.Query (U.typeMap X) (U.typeMap Y) // (U.omega qL).isSome}

/-- A middle query is answered by the high-level answer to its image under `ω`. -/
def middleSem (U : UpwardAbstraction ML MH) {X Y : QH.Ty} (q : U.middleQuery X Y) :
    MH.obj X ⟶ MH.obj Y :=
  MH.sem ((U.omega q.val).get q.property)

/-- **Proposition 78, first half.** An upward abstraction gives a downward abstraction from the
low-level model to the middle model, whose query map (the inclusion of the domain of `ω`) is
injective. -/
def toSpanLower (U : UpwardAbstraction ML MH) :
    DownwardAbstraction ML (spanMiddle MH U.middleQuery U.middleSem) where
  toTypeAlignment := U.toTypeAlignment
  queryMap q := q.val
  consistent q := U.consistent q.val _ (Option.some_get q.property).symm

/-- The query map of `toSpanLower` is injective. -/
theorem toSpanLower_queryMap_injective (U : UpwardAbstraction ML MH) {X Y : QH.Ty} :
    Function.Injective (U.toSpanLower.queryMap (X := X) (Y := Y)) :=
  fun _ _ h ↦ Subtype.ext h

/-- **Proposition 78, second half.** The map from the middle queries to the high-level queries,
`q ↦ ω q`, is surjective and strict: it preserves answers on the nose (`τ = id`). -/
theorem toSpanUpper (U : UpwardAbstraction ML MH) {X Y : QH.Ty} :
    Function.Surjective (fun q : U.middleQuery X Y ↦ (U.omega q.val).get q.property) ∧
      ∀ q : U.middleQuery X Y, MH.sem ((U.omega q.val).get q.property) = U.middleSem q := by
  refine ⟨fun qH ↦ ?_, fun _ ↦ rfl⟩
  obtain ⟨qL, hqL⟩ := U.omega_surjective qH
  exact ⟨⟨qL, by simp [hqL]⟩, by simp [hqL]⟩

/-- **Proposition 78, the second downward abstraction** `(ω̃, id)` from the high-level model to the
middle model. Its map on types is the identity, its abstraction maps are identities, and it sends a
middle query `q` down to the high-level query `ω̃(q) = ω(q)`. It is strict, and its query map is
surjective (`toSpanUpper`). -/
def toSpanUpperDownward (U : UpwardAbstraction ML MH) :
    DownwardAbstraction MH (spanMiddle MH U.middleQuery U.middleSem) where
  typeMap X := X
  tau X := 𝟙 (MH.obj X)
  tau_epi X := (inferInstance : Epi (𝟙 (MH.obj X)))
  tau_deterministic X := (inferInstance : Deterministic (𝟙 (MH.obj X)))
  queryMap q := (U.omega q.val).get q.property
  consistent _ := (Category.comp_id _).trans (Category.id_comp _).symm

open Classical in
/-- **Proposition 78, converse.** A downward abstraction `D` from `L` to a middle model with
injective query map, together with a strict surjective map `up` from the middle queries to the
high-level queries, gives an upward abstraction: `ω (π q) = up q`. -/
noncomputable def ofSpan {QM : QH.Ty → QH.Ty → Type w₄}
    {semM : ∀ {X Y : QH.Ty}, QM X Y → (MH.obj X ⟶ MH.obj Y)}
    (D : DownwardAbstraction ML (spanMiddle MH QM semM))
    (hinj : ∀ {X Y : QH.Ty}, Function.Injective (D.queryMap (X := X) (Y := Y)))
    (up : ∀ {X Y : QH.Ty}, QM X Y → QH.Query X Y)
    (hup : ∀ {X Y : QH.Ty}, Function.Surjective (up (X := X) (Y := Y)))
    (hstrict : ∀ {X Y : QH.Ty} (q : QM X Y), MH.sem (up q) = semM q) :
    UpwardAbstraction ML MH where
  toTypeAlignment := D.toTypeAlignment
  omega qL := if h : ∃ qM, D.queryMap qM = qL then some (up h.choose) else none
  omega_surjective qH := by
    obtain ⟨qM, rfl⟩ := hup qH
    refine ⟨D.queryMap qM, ?_⟩
    have h : ∃ qM', D.queryMap qM' = D.queryMap qM := ⟨qM, rfl⟩
    simp only [h, dite_true]
    rw [hinj h.choose_spec]
  consistent qL qH h := by
    split_ifs at h with hex
    cases Option.some_inj.1 h
    have := D.consistent hex.choose
    rw [hex.choose_spec] at this
    rw [hstrict]
    exact this

end UpwardAbstraction

end CompositionalAbstraction
