import LeanInterp.CompositionalAbstraction.Causal.ExactTransformation

/-!
# Monoid structure on query signatures (Lorenz and Tull, Appendix B, Definition 68)

Interventions can be applied one after the other. Definition 68 records this as extra structure on
a query signature.

* A query signature `Q` has **monoid structure** when each query is a pair of a query of a simpler
  signature `T` (with the same types) and an element of a monoid `M_Q`.
* `Q` **forms a monoid** when `T` has two types `in`, `out` and one query `in → out`. Then the
  queries are just the elements of `M_Q`.
* A map of signatures is a **homomorphism** when it acts on the two parts separately, and on the
  monoid part by a monoid homomorphism.

The map `ω` of an upward abstraction is partial, so we also define a **partial homomorphism**.
`Causal/InterventionMonoid.lean` uses these notions for Examples 69 and Proposition 70.

## Main declarations

* `QueryMonoidStructure`, `QueryMonoidStructure.FormsMonoid`, `QueryMonoidStructure.IsHom`:
  Definition 68.
* `ioMonoidStructure`, `ioMonoidStructure_formsMonoid`: Example 69 (3), `I^io` forms a monoid.
* `IsPartialHom`, `isPartialHom_of_monoidHom`, `isPartialHom_of_injective`: partial maps that
  respect composition.
-/

namespace CompositionalAbstraction

open CategoryTheory

universe w w₁ w₂ w₃ w₄

/-! ## Definition 68 -/

/-- **Definition 68 (monoid structure).** A query signature `Q` has monoid structure when there is
a signature `T` with the same types (`base`) and a monoid `M_Q` (`Carrier`) such that the queries
`X → Y` of `Q` are the pairs of a query `X → Y` of `T` and an element of `M_Q`. -/
structure QueryMonoidStructure (Q : QuerySignature.{w₁, w₂}) where
  /-- The queries of the signature `T`. -/
  base : Q.Ty → Q.Ty → Type w₂
  /-- The monoid `M_Q`. -/
  Carrier : Type w₂
  /-- The monoid structure of `M_Q`. -/
  [monoid : Monoid Carrier]
  /-- Each query of `Q` is a pair of a query of `T` and an element of `M_Q`. -/
  split : ∀ X Y, Q.Query X Y ≃ base X Y × Carrier

attribute [instance] QueryMonoidStructure.monoid

namespace QueryMonoidStructure

variable {Q : QuerySignature.{w₁, w₂}} {Q' : QuerySignature.{w₃, w₄}}

/-- **Definition 68, "Q forms a monoid".** The signature `T` has two types `in` and `out` and
precisely one query, from `in` to `out`. Then the queries of `Q` are the elements of `M_Q`. -/
def FormsMonoid (S : QueryMonoidStructure Q) : Prop :=
  ∃ i o : Q.Ty, i ≠ o ∧ (∀ X, X = i ∨ X = o) ∧ Nonempty (S.base i o ≃ PUnit.{w₂ + 1}) ∧
    ∀ X Y, ¬ (X = i ∧ Y = o) → IsEmpty (S.base X Y)

/-- **Definition 68, homomorphism.** A map `F` from `Q` to `Q'` (a map on types and on queries) is
a homomorphism when it factors as `F (q, m) = (F_Q q, F_M m)` with `F_M : M_Q → M_Q'` a monoid
homomorphism. -/
def IsHom (S : QueryMonoidStructure Q) (S' : QueryMonoidStructure Q') (typeMap : Q.Ty → Q'.Ty)
    (F : ∀ {X Y : Q.Ty}, Q.Query X Y → Q'.Query (typeMap X) (typeMap Y)) : Prop :=
  ∃ (FQ : ∀ {X Y : Q.Ty}, S.base X Y → S'.base (typeMap X) (typeMap Y))
    (FM : S.Carrier →* S'.Carrier), ∀ X Y (q : Q.Query X Y),
      S'.split _ _ (F q) = (FQ (S.split X Y q).1, FM (S.split X Y q).2)

end QueryMonoidStructure

/-- The two-type signature with one query `in → out`, the signature `T` of a signature that forms
a monoid. -/
def ioBase : Causal.IOType → Causal.IOType → Type w
  | .input, .output => PUnit
  | _, _ => PEmpty

/-- **Definition 68 for `I^io`.** For a monoid `I` of interventions, the signature `I^io` has the
monoid structure with `T` the single query `in → out` and `M_Q = I`. -/
def ioMonoidStructure (I : Type w) [Monoid I] : QueryMonoidStructure (Causal.ioSignature I) where
  base := ioBase
  Carrier := I
  split
    | .input, .output => (Equiv.punitProd I).symm
    | .input, .input => Equiv.equivOfIsEmpty PEmpty (PEmpty × I)
    | .output, .input => Equiv.equivOfIsEmpty PEmpty (PEmpty × I)
    | .output, .output => Equiv.equivOfIsEmpty PEmpty (PEmpty × I)

/-- **Example 69 (3).** The signature `I^io` of a monoid of interventions forms a monoid. -/
theorem ioMonoidStructure_formsMonoid (I : Type w) [Monoid I] :
    (ioMonoidStructure I).FormsMonoid := by
  refine ⟨.input, .output, nofun, fun X ↦ ?_, ⟨Equiv.refl PUnit.{w + 1}⟩, fun X Y h ↦ ?_⟩
  · cases X
    exacts [Or.inl rfl, Or.inr rfl]
  · cases X <;> cases Y <;> first | exact (h ⟨rfl, rfl⟩).elim | exact ⟨nofun⟩

/-- A **partial homomorphism**: a partial map `ω` of monoids that sends the unit to the unit and,
where it is defined on `a` and `b`, is defined on `a * b` with `ω(a * b) = ω(a) * ω(b)`. This is
the sense in which the partial map `ω` of an upward abstraction is a homomorphism. -/
def IsPartialHom {M N : Type*} [Monoid M] [Monoid N] (ω : M → Option N) : Prop :=
  ω 1 = some 1 ∧ ∀ a b a' b', ω a = some a' → ω b = some b' → ω (a * b) = some (a' * b')

/-- A total monoid homomorphism is a partial homomorphism. -/
theorem isPartialHom_of_monoidHom {M N : Type*} [Monoid M] [Monoid N] (f : M →* N) :
    IsPartialHom (fun a ↦ some (f a)) := by
  refine ⟨by simp, fun a b a' b' ha hb ↦ ?_⟩
  simp only [Option.some.injEq] at ha hb ⊢
  rw [map_mul, ha, hb]

open Classical in
/-- Given monoid homomorphisms `f : C → A` (injective) and `g : C → B`, the partial map
`ω(f c) = g c`, undefined outside the image of `f`, is a partial homomorphism. This is the shape of
`ω` in Proposition 70 (a): `f` sends `Do(π(S) = p)` to the low-level intervention and `g` sends it
to `Do(S = τ(p))`. -/
theorem isPartialHom_of_injective {A B C : Type*} [Monoid A] [Monoid B] [Monoid C] (f : C →* A)
    (g : C →* B) (hf : Function.Injective f) :
    IsPartialHom fun a : A ↦ if h : ∃ c, f c = a then some (g h.choose) else none := by
  have key : ∀ c, (if h : ∃ c', f c' = f c then some (g h.choose) else none) = some (g c) := by
    intro c
    split
    · rename_i h
      rw [hf h.choose_spec]
    · rename_i h
      exact absurd ⟨c, rfl⟩ h
  have hone := key 1
  rw [map_one, map_one] at hone
  refine ⟨hone, fun a b a' b' ha hb ↦ ?_⟩
  beta_reduce at ha hb ⊢
  by_cases hA : ∃ c, f c = a
  · by_cases hB : ∃ c, f c = b
    · obtain ⟨c, rfl⟩ := hA
      obtain ⟨d, rfl⟩ := hB
      have ha' : g c = a' := Option.some_injective _ ((key c).symm.trans ha)
      have hb' : g d = b' := Option.some_injective _ ((key d).symm.trans hb)
      have hcd := key (c * d)
      rw [map_mul, map_mul] at hcd
      rw [hcd, ha', hb']
    · simp [hB] at hb
  · simp [hA] at ha

end CompositionalAbstraction
