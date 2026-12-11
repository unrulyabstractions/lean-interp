import Mathlib.Basic.Real.Basic

/-!
# Hackability, equivalence and simplification (Skalse et al. 2022, Section 4.2)

Skalse, Howe, Krasheninnikov and Krueger ask when optimizing a **proxy** reward can hurt a
**true** reward. Only the order that each reward puts on the policies matters. Two rewards are
**hackable** relative to a set of policies if some pair of policies is ranked strictly one way
by the first reward and strictly the opposite way by the second. They are **unhackable**
otherwise.

We keep the definitions general. A "policy" is any element of a type `P`, and a reward is
summarized by its **value function** `J : P → ℝ`, the expected return of each policy. Later
files specialize `J` to the pairing `⟨R, F π⟩` of a reward vector with the occupancy vector
of the policy. Nothing in this file needs an MDP.

Main declarations:

* `Hackable`, `Unhackable` (Definition 1), `Trivial`, `Equivalent`.
* `IsSimplification` (Definition 2) and `Refines`, the paper's `⊴` relation.
* `unhackable_symm`: unhackability is symmetric.
* `unhackable_of_trivial`, `unhackable_of_equivalent`, `IsSimplification.unhackable`: the
  three easy ways to be unhackable.
* `unhackable_of_simplifications`: `R₁ ⊴ R₂ ⊵ R₃` makes `R₁` and `R₃` unhackable.
* `not_unhackable_of_refinements_flip`: the reverse chain `R₁ ⊵ R₂ ⊴ R₃` need not,
  by the paper's footnote 5.
* `equivalent_iff_unhackable_and_eq`: equivalence is unhackability plus equal ties.
-/

namespace RewardHacking

variable {P : Type*}

/-- **Definition 1.** The value functions `J₁` and `J₂` are **hackable** on the policy set `S`
if there are policies `π, π' ∈ S` with `J₁ π < J₁ π'` and `J₂ π > J₂ π'`. Optimizing one
reward then strictly helps by its own measure while strictly hurting by the other's. -/
def Hackable (J₁ J₂ : P → ℝ) (S : Set P) : Prop :=
  ∃ π ∈ S, ∃ π' ∈ S, J₁ π < J₁ π' ∧ J₂ π' < J₂ π

/-- **Definition 1.** `J₁` and `J₂` are **unhackable** on `S` if they are not hackable. -/
def Unhackable (J₁ J₂ : P → ℝ) (S : Set P) : Prop := ¬ Hackable J₁ J₂ S

/-- `J` is **trivial** on `S` if it gives all policies of `S` the same value. -/
def Trivial (J : P → ℝ) (S : Set P) : Prop := ∀ π ∈ S, ∀ π' ∈ S, J π = J π'

/-- `J₁` and `J₂` are **equivalent** on `S` if they induce the same ordering of `S`: for all
`π, π' ∈ S`, `J₁ π ≤ J₁ π'` exactly when `J₂ π ≤ J₂ π'`. -/
def Equivalent (J₁ J₂ : P → ℝ) (S : Set P) : Prop :=
  ∀ π ∈ S, ∀ π' ∈ S, (J₁ π ≤ J₁ π' ↔ J₂ π ≤ J₂ π')

/-- **Definition 2.** `J₂` is a **simplification** of `J₁` on `S` if it only turns strict
inequalities into ties, never reverses them, keeps every tie, and breaks no tie of `J₁`, while
turning at least one strict inequality of `J₁` into a tie. A simplification of `J₁` that is
trivial is a **trivial simplification**. -/
def IsSimplification (J₂ J₁ : P → ℝ) (S : Set P) : Prop :=
  (∀ π ∈ S, ∀ π' ∈ S, J₁ π < J₁ π' → J₂ π ≤ J₂ π') ∧
  (∀ π ∈ S, ∀ π' ∈ S, J₁ π = J₁ π' → J₂ π = J₂ π') ∧
  ∃ π ∈ S, ∃ π' ∈ S, J₂ π = J₂ π' ∧ J₁ π ≠ J₁ π'

/-- The paper's `R₂ ⊴ R₁`, read "`R₂` is a simplification of `R₁`". We write `Refines J₁ J₂ S`
for "`J₁` refines `J₂`", the same relation with the arguments flipped. -/
abbrev Refines (J₁ J₂ : P → ℝ) (S : Set P) : Prop := IsSimplification J₂ J₁ S

/-- Unhackability is symmetric: swap the two policies in Definition 1. -/
theorem unhackable_symm {J₁ J₂ : P → ℝ} {S : Set P} (h : Unhackable J₁ J₂ S) :
    Unhackable J₂ J₁ S := by
  rintro ⟨π, hπ, π', hπ', h₁, h₂⟩
  exact h ⟨π', hπ', π, hπ, h₂, h₁⟩

/-- A trivial value function is unhackable against any other. -/
theorem unhackable_of_trivial {J₁ J₂ : P → ℝ} {S : Set P} (h : Trivial J₁ S) :
    Unhackable J₁ J₂ S := by
  rintro ⟨π, hπ, π', hπ', h₁, -⟩
  exact (ne_of_lt h₁) (h π hπ π' hπ')

/-- Equivalent value functions are unhackable. -/
theorem unhackable_of_equivalent {J₁ J₂ : P → ℝ} {S : Set P} (h : Equivalent J₁ J₂ S) :
    Unhackable J₁ J₂ S := by
  rintro ⟨π, hπ, π', hπ', h₁, h₂⟩
  exact absurd ((h π' hπ' π hπ).2 h₂.le) (not_le.2 h₁)

/-- **Section 4.2.** A simplification is unhackable against the value function it simplifies.
The paper calls simplification an asymmetric special case of unhackability. -/
theorem IsSimplification.unhackable {J₁ J₂ : P → ℝ} {S : Set P}
    (h : IsSimplification J₂ J₁ S) : Unhackable J₁ J₂ S := by
  rintro ⟨π, hπ, π', hπ', h₁, h₂⟩
  exact absurd (h.1 π hπ π' hπ' h₁) (not_le.2 h₂)

/-- Equivalence is unhackability together with agreement on ties: this is the shape of the
paper's proof of Theorem 1. -/
theorem equivalent_iff_unhackable_and_eq {J₁ J₂ : P → ℝ} {S : Set P} :
    Equivalent J₁ J₂ S ↔
      Unhackable J₁ J₂ S ∧ ∀ π ∈ S, ∀ π' ∈ S, (J₁ π = J₁ π' ↔ J₂ π = J₂ π') := by
  refine ⟨fun h => ⟨unhackable_of_equivalent h, fun π hπ π' hπ' => ?_⟩, fun ⟨hu, he⟩ => ?_⟩
  · constructor <;> intro e
    · exact le_antisymm ((h π hπ π' hπ').1 e.le) ((h π' hπ' π hπ).1 e.ge)
    · exact le_antisymm ((h π hπ π' hπ').2 e.le) ((h π' hπ' π hπ).2 e.ge)
  · intro π hπ π' hπ'
    have hu' := unhackable_symm hu
    refine ⟨fun h₁ => ?_, fun h₂ => ?_⟩
    · rcases h₁.lt_or_eq with h₁ | h₁
      · by_contra h₂
        exact hu ⟨π, hπ, π', hπ', h₁, not_le.1 h₂⟩
      · exact ((he π hπ π' hπ').1 h₁).le
    · rcases h₂.lt_or_eq with h₂ | h₂
      · by_contra h₁
        exact hu' ⟨π, hπ, π', hπ', h₂, not_le.1 h₁⟩
      · exact ((he π hπ π' hπ').2 h₂).le

/-- **Section 4.2, footnote 4.** If `R₁ ⊴ R₂ ⊵ R₃` (both `J₁` and `J₃` simplify `J₂`), then
`R₁` and `R₃` are unhackable. Both only ever collapse strict inequalities of `J₂`, so neither
can reverse one. -/
theorem unhackable_of_simplifications {J₁ J₂ J₃ : P → ℝ} {S : Set P}
    (h₁ : IsSimplification J₁ J₂ S) (h₃ : IsSimplification J₃ J₂ S) :
    Unhackable J₁ J₃ S := by
  rintro ⟨π, hπ, π', hπ', a, b⟩
  have hb : J₂ π' < J₂ π := by
    by_contra hnot
    rcases (not_lt.1 hnot).lt_or_eq with hlt | heq
    · exact absurd (h₃.1 π hπ π' hπ' hlt) (not_le.2 b)
    · exact absurd (h₃.2.1 π hπ π' hπ' heq) (ne_of_gt b)
  exact absurd (h₁.1 π' hπ' π hπ hb) (not_le.2 a)

/-- **Section 4.2, footnote 5.** The flipped chain `R₁ ⊵ R₂ ⊴ R₃` need not give unhackability.
Take `R₂` trivial on a set with two policies, and `R₁`, `R₃` two opposite rewards. Both
`R₁` and `R₃` refine `R₂`, but they are hackable. We use the concrete set `Bool` with
`J₂ = 0`, `J₁ = id` and `J₃ = -id`. -/
theorem not_unhackable_of_refinements_flip :
    ∃ (J₁ J₂ J₃ : Bool → ℝ),
      IsSimplification J₂ J₁ Set.univ ∧ IsSimplification J₂ J₃ Set.univ ∧
        Hackable J₁ J₃ Set.univ := by
  refine ⟨fun b => if b then 1 else 0, fun _ => 0, fun b => if b then 0 else 1,
    ⟨?_, ?_, false, trivial, true, trivial, rfl, by simp⟩,
    ⟨?_, ?_, false, trivial, true, trivial, rfl, by simp⟩,
    false, trivial, true, trivial, by simp, by simp⟩ <;> simp

/-! ### Transfer along a map of policies -/

section Image

variable {Q : Type*} (f : Q → P)

/-- Hackability of value functions `J₁ ∘ f` and `J₂ ∘ f` on a set `S` of policies is
hackability of `J₁` and `J₂` on the image `f '' S`. This moves statements about policies to
statements about their occupancy vectors. -/
theorem hackable_comp_iff {J₁ J₂ : P → ℝ} {S : Set Q} :
    Hackable (J₁ ∘ f) (J₂ ∘ f) S ↔ Hackable J₁ J₂ (f '' S) := by
  constructor
  · rintro ⟨a, ha, b, hb, h₁, h₂⟩
    exact ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, h₁, h₂⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h₁, h₂⟩
    exact ⟨a, ha, b, hb, h₁, h₂⟩

/-- Unhackability transfers along a map of policies, as `hackable_comp_iff`. -/
theorem unhackable_comp_iff {J₁ J₂ : P → ℝ} {S : Set Q} :
    Unhackable (J₁ ∘ f) (J₂ ∘ f) S ↔ Unhackable J₁ J₂ (f '' S) :=
  not_congr (hackable_comp_iff f)

/-- Triviality transfers along a map of policies. -/
theorem trivial_comp_iff {J : P → ℝ} {S : Set Q} :
    Trivial (J ∘ f) S ↔ Trivial J (f '' S) := by
  constructor
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact h a ha b hb
  · intro h a ha b hb
    exact h (f a) ⟨a, ha, rfl⟩ (f b) ⟨b, hb, rfl⟩

/-- Equivalence transfers along a map of policies. -/
theorem equivalent_comp_iff {J₁ J₂ : P → ℝ} {S : Set Q} :
    Equivalent (J₁ ∘ f) (J₂ ∘ f) S ↔ Equivalent J₁ J₂ (f '' S) := by
  constructor
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact h a ha b hb
  · intro h a ha b hb
    exact h (f a) ⟨a, ha, rfl⟩ (f b) ⟨b, hb, rfl⟩

end Image

/-- **Two policies leave no room.** On a set of exactly two policies `p`, `q`, if `J₁` ranks
`p` below `q`, every non-trivial `J₂` that is unhackable with `J₁` ranks them the same way, so
`J₂` is equivalent to `J₁`. This is why Skalse et al.'s Theorem 2 needs more than two
policies. -/
theorem equivalent_of_two_policies {J₁ J₂ : P → ℝ} {p q : P} (hlt : J₁ p < J₁ q)
    (hnt : ¬ Trivial J₂ {p, q}) (hu : Unhackable J₁ J₂ {p, q}) :
    Equivalent J₁ J₂ {p, q} := by
  have hne : J₂ p ≠ J₂ q := fun h => hnt (by
    intro a ha b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [h])
  have hle : J₂ p < J₂ q :=
    lt_of_le_of_ne (not_lt.1 fun h => hu ⟨p, by simp, q, by simp, hlt, h⟩) hne
  intro a ha b hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [hlt.le, hle.le, hlt.not_ge, hle.not_ge]

/-- **Two policies admit no non-trivial simplification.** A simplification must tie two policies
that `J₁` separates. On a two-policy set that tie makes `J₂` trivial. This is why
Skalse et al.'s Corollary 3 needs more than two policies. -/
theorem not_isSimplification_of_two {J₁ J₂ : P → ℝ} {p q : P}
    (hnt : ¬ Trivial J₂ {p, q}) : ¬ IsSimplification J₂ J₁ {p, q} := by
  rintro ⟨-, -, a, ha, b, hb, hab, hne⟩
  apply hnt
  intro x hx y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hx hy
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first
    | exact absurd rfl hne
    | rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | rfl | exact hab | exact hab.symm

end RewardHacking
