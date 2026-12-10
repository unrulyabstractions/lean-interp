import LeanInterp.CompositionalAbstraction.Quantum.Processes

/-!
# Copying classical systems in `QC` (Lorenz and Tull, Example 57 and Section 7.2)

`QC` has discarding on every system: it is the trace (`QC.discard`). It has copying only on
classical systems. A classical value can be read twice; by the no-cloning theorem a quantum state
cannot be duplicated. So `QC` is a terminal symmetric monoidal category, not a Markov category.
Its classical part is a Markov category. By `Quantum/FStochEmbedding.lean`, its channels between
finite sets are the stochastic matrices of the paper's `FStoch`.

The classical causal models of Section 7 (Examples 60, 63, 64 and 77) live in this classical part.
Their diagrams copy classical wires, so we need the copy maps and their laws.

## The encoding

A system `A` is **classical** when its quantum part is one-dimensional, that is when
`A.quantum` has exactly one element (`[Unique A.quantum]`). Copying sends `x` to `(x, x)`; it is
a renaming (`QC.relabel`), so all of its laws reduce to equations between functions.

## Main declarations

* `QC.copy`: copying a classical system.
* `QC.comonObj`, `QC.isCommComonObj`: copying and discarding form a commutative comonoid on every
  classical system.
* `QC.copy_tensor`: copying a pair copies each component.
* `QC.copy_discard_left`, `QC.copy_discard_right`: copying and discarding one copy does nothing.
* `QC.classicalPart`, `QC.ClassicalQC`: the full subcategory of classical systems. It is a
  `CopyDiscardCategory` (`QC.classicalCopyDiscard`) and a `MarkovCategory`
  (`QC.classicalMarkov`), with the copies of `QC`.
-/

namespace CompositionalAbstraction.Quantum

open CategoryTheory MonoidalCategory ComonObj

/-- A pair of one-element types has one element. -/
instance uniqueProd {α β : Type} [Unique α] [Unique β] : Unique (α × β) where
  default := (default, default)
  uniq _ := Prod.ext (Unique.eq_default _) (Unique.eq_default _)

namespace QC

/-! ## Renamings into classical systems -/

/-- Into a system with a one-dimensional quantum part, a renaming only depends on what it does
to classical values. -/
theorem relabel_eq_relabel {A B : QC} [Subsingleton B.quantum] {g g' : A.classical → B.classical}
    (h : g = g') (e e' : A.quantum ≃ B.quantum) : relabel g e = relabel g' e' := by
  subst h
  congr
  exact Equiv.ext fun _ ↦ Subsingleton.elim _ _

/-- The associator is the renaming that regroups triples. -/
theorem associator_hom_eq (A B C : QC) :
    (α_ A B C).hom = relabel (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := rfl

/-- The inverse associator is the renaming that regroups triples the other way. -/
theorem associator_inv_eq (A B C : QC) :
    (α_ A B C).inv = relabel (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := rfl

/-- The inverse left unitor is the renaming `x ↦ (⋆, x)`. -/
theorem leftUnitor_inv_eq (A : QC) :
    (λ_ A).inv = relabel (Equiv.punitProd _).symm (Equiv.punitProd _).symm := rfl

/-- The inverse right unitor is the renaming `x ↦ (x, ⋆)`. -/
theorem rightUnitor_inv_eq (A : QC) :
    (ρ_ A).inv = relabel (Equiv.prodPUnit _).symm (Equiv.prodPUnit _).symm := rfl

/-- The braiding is the renaming that swaps pairs. -/
theorem braiding_hom_eq (A B : QC) :
    (β_ A B).hom = relabel (Equiv.prodComm _ _) (Equiv.prodComm _ _) := rfl

/-- Whiskering a renaming on the left gives a renaming. -/
theorem whiskerLeft_relabel (A : QC) {B C : QC} (g : B.classical → C.classical)
    (e : B.quantum ≃ C.quantum) :
    A ◁ relabel g e = relabel (B := A ⊗ C) (Prod.map id g) ((Equiv.refl _).prodCongr e) := by
  rw [whiskerLeft_eq, id_eq_relabel, tensorHom_relabel]

/-- Whiskering a renaming on the right gives a renaming. -/
theorem whiskerRight_relabel {A B : QC} (g : A.classical → B.classical)
    (e : A.quantum ≃ B.quantum) (C : QC) :
    relabel g e ▷ C = relabel (B := B ⊗ C) (Prod.map g id) (e.prodCongr (Equiv.refl _)) := by
  rw [whiskerRight_eq, id_eq_relabel, tensorHom_relabel]

/-! ## Copying -/

/-- The unit object is classical: its quantum part has one basis label. -/
instance uniqueUnitQuantum : Unique (𝟙_ QC).quantum := inferInstanceAs (Unique Unit)

/-- Two classical systems side by side form a classical system. -/
instance uniqueTensorQuantum (A B : QC) [Unique A.quantum] [Unique B.quantum] :
    Unique (A ⊗ B).quantum :=
  inferInstanceAs (Unique (A.quantum × B.quantum))

variable (A : QC) [Unique A.quantum]

/-- **Copying** a classical system: the value `x` becomes the pair `(x, x)`. -/
def copy : A ⟶ A ⊗ A := relabel (fun x ↦ (x, x)) (Equiv.ofUnique _ _)

/-- Discarding a classical system is the renaming that forgets the value. -/
theorem discard_eq_relabel : discard A = relabel (B := unit) (fun _ ↦ ()) (Equiv.ofUnique _ _) :=
  (eq_discard _).symm

/-- **Copying and discarding form a comonoid** on every classical system: discarding either copy
gives back the original, and copying twice in either order gives the same three copies. -/
instance comonObj : ComonObj A where
  counit := discard A
  comul := copy A
  counit_comul := by
    rw [discard_eq_relabel, whiskerRight_relabel, copy, relabel_comp, leftUnitor_inv_eq]
    exact relabel_eq_relabel rfl _ _
  comul_counit := by
    rw [discard_eq_relabel, whiskerLeft_relabel, copy, relabel_comp, rightUnitor_inv_eq]
    exact relabel_eq_relabel rfl _ _
  comul_assoc := by
    rw [copy, whiskerLeft_relabel, whiskerRight_relabel, relabel_comp, associator_hom_eq,
      relabel_comp, relabel_comp]
    exact relabel_eq_relabel rfl _ _

/-- The comonoid's copy map is `QC.copy`. -/
theorem comul_eq : Δ[A] = copy A := rfl

/-- The comonoid's discard map is `QC.discard`, the trace. -/
theorem counit_eq : ε[A] = discard A := rfl

/-- **Copying is commutative**: swapping the two copies changes nothing. -/
instance isCommComonObj : IsCommComonObj A where
  comul_comm := by
    rw [comul_eq, copy, braiding_hom_eq, relabel_comp]
    exact relabel_eq_relabel rfl _ _

variable {A}

/-- Every process into the unit is discarding, so discarding is natural: discarding the output of
any process is discarding its input. -/
theorem comp_counit {B : QC} [Unique B.quantum] (f : A ⟶ B) : f ≫ ε[B] = ε[A] :=
  comp_discard f

/-- **Copying a pair copies each component**: `Δ[A ⊗ B] = (Δ[A] ⊗ Δ[B]) ≫ μ`, where `μ`
regroups `(a, a', b, b')` as `(a, b, a', b')`. -/
theorem copy_tensor (B : QC) [Unique B.quantum] :
    copy (A ⊗ B) = (copy A ⊗ₘ copy B) ≫ tensorμ A A B B := by
  simp only [tensorμ, copy, tensorHom_def', tensorHom_relabel, associator_hom_eq,
    associator_inv_eq, braiding_hom_eq, whiskerLeft_relabel, whiskerRight_relabel, relabel_comp]
  exact relabel_eq_relabel rfl _ _

variable (A)

/-- Copying and then discarding the second copy does nothing. -/
theorem copy_discard_right : copy A ≫ (A ◁ discard A) ≫ (ρ_ A).hom = 𝟙 A := by
  rw [← counit_eq, ← comul_eq, ← Category.assoc, ComonObj.comul_counit, Iso.inv_hom_id]

/-- Copying and then discarding the first copy does nothing. -/
theorem copy_discard_left : copy A ≫ (discard A ▷ A) ≫ (λ_ A).hom = 𝟙 A := by
  rw [← counit_eq, ← comul_eq, ← Category.assoc, ComonObj.counit_comul, Iso.inv_hom_id]

/-! ## The classical part of `QC` is a Markov category -/

/-- A system is **classical** when its quantum part has exactly one basis label: the Hilbert space
is `ℂ`, a thin wire. -/
def classicalPart : ObjectProperty QC := fun A ↦ Nonempty (Unique A.quantum)

/-- Classical systems contain the unit and are closed under putting systems side by side. -/
instance classicalPart_isMonoidal : classicalPart.IsMonoidal where
  prop_unit := ⟨uniqueUnitQuantum⟩
  prop_tensor _ _ := fun ⟨_⟩ ⟨_⟩ ↦ ⟨uniqueTensorQuantum _ _⟩

/-- The **classical part of `QC`**: the full subcategory of classical systems. Example 57 says it
is the paper's `FStoch`; we prove only that its channels between finite sets are stochastic
matrices (`classicalChannelEquiv`), not an equivalence of categories. -/
abbrev ClassicalQC : Type 1 := classicalPart.FullSubcategory

/-- The chosen one-element structure on the quantum part of a classical system. -/
noncomputable instance (X : ClassicalQC) : Unique X.obj.quantum := X.property.some

/-- In the classical part, the regrouping map `μ` is the one of `QC`. -/
theorem ClassicalQC.tensorμ_hom (X₁ X₂ Y₁ Y₂ : ClassicalQC) :
    (tensorμ X₁ X₂ Y₁ Y₂).hom = tensorμ X₁.obj X₂.obj Y₁.obj Y₂.obj := by
  simp [tensorμ]
  rfl

/-- Copying and discarding in the classical part are those of `QC`. -/
noncomputable instance classicalComonObj (X : ClassicalQC) : ComonObj X where
  counit := ObjectProperty.homMk (discard X.obj)
  comul := ObjectProperty.homMk (copy X.obj)
  counit_comul := by
    ext1
    exact counit_comul X.obj
  comul_counit := by
    ext1
    exact comul_counit X.obj
  comul_assoc := by
    ext1
    exact comul_assoc X.obj

/-- Copying in the classical part is commutative. -/
instance classicalIsCommComonObj (X : ClassicalQC) : IsCommComonObj X := ⟨by
  ext1
  exact IsCommComonObj.comul_comm X.obj⟩

/-- **The classical part of `QC` is a copy-discard category**, with the copies of `QC`. -/
noncomputable instance classicalCopyDiscard : CopyDiscardCategory ClassicalQC where
  copy_tensor X Y := by
    ext1
    rw [ObjectProperty.FullSubcategory.comp_hom, ClassicalQC.tensorμ_hom]
    exact (relabel_eq_relabel rfl _ _).trans (copy_tensor (A := X.obj) Y.obj)
  discard_tensor X Y := by
    ext1
    exact (eq_discard (A := (X ⊗ Y).obj) _).trans (eq_discard _).symm
  copy_unit := by
    ext1
    exact relabel_eq_relabel rfl _ _
  discard_unit := by
    ext1
    exact (eq_discard (A := unit) _).trans (eq_discard _).symm

/-- **The classical part of `QC` is a Markov category** (Definition 2): discarding is natural,
because every morphism of `QC` preserves the trace. -/
noncomputable instance classicalMarkov : MarkovCategory ClassicalQC where
  discard_natural {X _} f := by
    ext1
    exact (eq_discard (A := X.obj) _).trans (eq_discard _).symm

end QC

end CompositionalAbstraction.Quantum
