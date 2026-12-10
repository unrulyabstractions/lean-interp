import LeanInterp.CausalAbstraction.InterventionAlgebra.Hard

/-!
# Words of interventions and Theorem 20 (Geiger et al., Section 2.2)

Take any set `A` with an equivalence relation. Think of each letter of `A` as an atomic
intervention and of equivalent letters as interventions on the same variable. A word over `A` is
then a sequence of interventions. Definition 17 identifies two words when they are related by the
two laws of hard interventions: letters on different variables commute, and a later letter on a
variable erases an earlier one. Theorem 20 says that the words modulo these laws form an
intervention algebra.

The paper proves Lemma 19 with a normal form `Sort(Collapse(α))`. We use an equivalent normal
form that needs no ordering of the variables: the partial setting that a word of atomic
interventions produces. Two words are equivalent exactly when they produce the same partial
setting (`interventionCon_iff`). The inverse map rebuilds a word from a partial setting through
the universal property of `Φ` (`HardIntervention.lift`).

## Main declarations

* `interchangeRel`, `interventionCon`, `InterventionWords`: Definition 17.
* `wordToHard`: the normal form of Definition 18, in an order-free form.
* `interventionCon_iff`: Lemma 19.
* `isInterventionAlgebra_words`: Theorem 20.
-/

namespace CausalAbstraction

universe u

open PartialSetting

/-! ## Words of interventions modulo the two laws (Definitions 17 and 18, Lemma 19) -/

section Words

variable {A : Type u} (s : Setoid A)

/-- The two generating equations of Definition 17, Eq. (1), on words over `A`:
`x · y ≈ y · x` when `x` and `y` are not equivalent (they target different variables), and
`y · x ≈ x` when they are equivalent (the later one erases the earlier one). -/
def interchangeRel (α β : FreeMonoid A) : Prop :=
  (∃ x y, ¬ s x y ∧ α = .of x * .of y ∧ β = .of y * .of x) ∨
    (∃ x y, s x y ∧ α = .of y * .of x ∧ β = .of x)

/-- **Definition 17.** The relation `≈`: the smallest congruence on words that contains the two
equations of Eq. (1). -/
def interventionCon : Con (FreeMonoid A) := conGen (interchangeRel s)

/-- The words over `A` modulo `≈`, with concatenation (the algebra `(A*/≈, ⊙)` of Theorem 20). -/
abbrev InterventionWords := (interventionCon s).Quotient

/-- The signature of Theorem 20: one variable per equivalence class of `A`. -/
abbrev WordVar := Quotient s

/-- The values of the variable `c` are the members of the class `c`. -/
abbrev WordVal (c : WordVar s) : Type u := {a : A // Quotient.mk s a = c}

open Classical in
/-- Read a single letter `a` as the atomic hard intervention that sets its class to `a`. -/
noncomputable def letterToHard (a : A) : HardIntervention (WordVal s) :=
  HardIntervention.atom (Quotient.mk s a) ⟨a, rfl⟩

open Classical in
/-- Read a word as the composition of its letters' hard interventions. -/
noncomputable def wordToHard : FreeMonoid A →* HardIntervention (WordVal s) :=
  FreeMonoid.lift (letterToHard s)

/-- Lemma 19, one direction: words related by the interchange relation produce the same partial
setting. -/
theorem interchangeRel_le_ker :
    interchangeRel s ≤ ⇑(Con.ker (wordToHard s)) := by
  classical
  rintro α β (⟨x, y, hxy, rfl, rfl⟩ | ⟨x, y, hxy, rfl, rfl⟩)
  · rw [Con.ker_rel]
    simp only [map_mul, wordToHard, FreeMonoid.lift_eval_of, letterToHard]
    apply Subtype.ext
    simp only [HardIntervention.atom]
    convert PartialSetting.single_mul_comm (Val := WordVal s) _ _ _
    exact fun h ↦ hxy (Quotient.exact h)
  · rw [Con.ker_rel]
    simp only [map_mul, wordToHard, FreeMonoid.lift_eval_of, letterToHard]
    apply Subtype.ext
    simp only [HardIntervention.atom]
    convert PartialSetting.single_mul_single_of_eq (Val := WordVal s) _ _ _
    exact Quotient.sound (Setoid.symm hxy)

/-- The map from words modulo `≈` to hard interventions. -/
noncomputable def wordsToHard : InterventionWords s →* HardIntervention (WordVal s) :=
  (interventionCon s).lift (wordToHard s) (by
    rw [interventionCon, Con.conGen_le]; exact interchangeRel_le_ker s)

/-- Definition 17: in the quotient, letters on distinct variables commute. -/
theorem words_comm {x y : A} (h : ¬ s x y) :
    ((FreeMonoid.of x * FreeMonoid.of y : FreeMonoid A) : InterventionWords s) =
      ((FreeMonoid.of y * FreeMonoid.of x : FreeMonoid A) : InterventionWords s) :=
  (Con.eq _).2 (ConGen.Rel.of _ _ (Or.inl ⟨x, y, h, rfl, rfl⟩))

/-- Definition 17: in the quotient, a later letter on the same variable annihilates an earlier
one. -/
theorem words_annihilate {x y : A} (h : s x y) :
    ((FreeMonoid.of y * FreeMonoid.of x : FreeMonoid A) : InterventionWords s) =
      ((FreeMonoid.of x : FreeMonoid A) : InterventionWords s) :=
  (Con.eq _).2 (ConGen.Rel.of _ _ (Or.inr ⟨x, y, h, rfl, rfl⟩))

open Classical in
/-- The map back from hard interventions to words modulo `≈`. It sends the atomic intervention
`c := a` to the one-letter word `a`. It exists by the universal property of `Φ`, because one-letter
words already satisfy the two laws modulo `≈`. -/
noncomputable def hardToWords : HardIntervention (WordVal s) →* InterventionWords s :=
  HardIntervention.lift
    (g := fun _ a ↦ ((FreeMonoid.of a.val : FreeMonoid A) : InterventionWords s))
    (by
      rintro c d hcd ⟨a, rfl⟩ ⟨b, rfl⟩
      exact words_comm s fun h ↦ hcd (Quotient.sound h))
    (by
      rintro c ⟨a, rfl⟩ ⟨b, hb⟩
      have : s b a := Quotient.exact hb
      rw [← Con.coe_mul]
      exact words_annihilate s this)

/-- Theorem 20: reading a word as a hard intervention and back gives the word. -/
theorem hardToWords_wordsToHard (w : InterventionWords s) :
    hardToWords s (wordsToHard s w) = w := by
  classical
  induction w using Con.induction_on with
  | H w =>
    induction w using FreeMonoid.inductionOn with
    | one => simp
    | of x =>
      change hardToWords s (letterToHard s x) = _
      simp only [letterToHard, hardToWords]
      rw [HardIntervention.lift_atom]
    | mul x y hx hy =>
      rw [Con.coe_mul, map_mul, map_mul, hx, hy]

/-- Theorem 20: writing a hard intervention as a word and reading it back gives the hard
intervention. -/
theorem wordsToHard_hardToWords (i : HardIntervention (WordVal s)) :
    wordsToHard s (hardToWords s i) = i := by
  classical
  have : (wordsToHard s).comp (hardToWords s) = MonoidHom.id _ := by
    apply HardIntervention.hom_ext
    rintro c ⟨a, rfl⟩
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hardToWords]
    rw [HardIntervention.lift_atom]
    simp only [wordsToHard, Con.lift_coe, wordToHard, FreeMonoid.lift_eval_of, letterToHard]
  exact DFunLike.congr_fun this i

/-- **Lemma 19.** Two words are equivalent under `≈` exactly when they have the same normal form.
Our normal form is the partial setting that the word produces: for each variable, the value that
the last letter on that variable assigns. This carries the same information as the paper's
`Sort(Collapse(α))`, and it needs no choice of ordering of the variables. -/
theorem interventionCon_iff (α β : FreeMonoid A) :
    interventionCon s α β ↔ wordToHard s α = wordToHard s β := by
  constructor
  · intro h
    have hle : interventionCon s ≤ Con.ker (wordToHard s) := by
      rw [interventionCon, Con.conGen_le]; exact interchangeRel_le_ker s
    exact hle h
  · intro h
    rw [← Con.eq]
    have := congrArg (hardToWords s) h
    rwa [show wordToHard s α = wordsToHard s α from rfl,
      show wordToHard s β = wordsToHard s β from rfl,
      hardToWords_wordsToHard, hardToWords_wordsToHard] at this

/-- The isomorphism of Theorem 20 between words modulo `≈` and hard interventions. -/
noncomputable def wordsEquivHard : InterventionWords s ≃* HardIntervention (WordVal s) where
  toFun := wordsToHard s
  invFun := hardToWords s
  left_inv := hardToWords_wordsToHard s
  right_inv := wordsToHard_hardToWords s
  map_mul' := map_mul _

/-- **Theorem 20.** Words over any set `A` with an equivalence relation, taken modulo the two laws
of hard interventions, form an intervention algebra. The signature has one variable per class and
the members of a class as its values. -/
theorem isInterventionAlgebra_words : IsInterventionAlgebra (InterventionWords s) :=
  ⟨WordVar s, WordVal s, ⟨(wordsEquivHard s).symm⟩⟩

end Words

end CausalAbstraction
