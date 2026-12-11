import Mathlib

/-!
# Mappings and consistent mappings (Méloux et al., Definitions 2 and 3)

An explanation names an algorithm and says where the network computes it. The algorithm has
**high-level variables** `A_j`, each with a set of values (in the paper, the bits `0` and `1`).
A **mapping** `τ` (Definition 2) ties each high-level variable `A_j` to a group of neurons `V_j`
and reads a value of `A_j` off the activations of `V_j`. Each read-out map must be surjective, so
that every high-level value is realized by some activation vector.

A mapping is **consistent** (Definition 3) when reading and computing commute. Run the network
from the neurons of the parents `PA_j` to the neurons of `A_j` and read the result. Or read the
parents first and apply the algorithm's gate for `A_j`. Both routes must give the same value.

The paper draws this as a commuting square on all of `ℝ^{|V_{PA_j}|}`. Its interpretation search
(Section 3) checks the square only on the activations that the data produce. We formalize both.
`ConsistentOn` checks the square on a set of network states. `ConsistentEverywhere` checks it on
every activation vector, given the network's map from parent activations to child activations.
The second implies the first on states that the network computes
(`ConsistentEverywhere.consistentOn`).
`LiteralConsistency.lean` shows that the second is much stronger.

## Main declarations

* `Mapping`: Definition 2. `Mapping.IsDisjoint`: the disjointness assumption of Section 2.3.
* `GateAlgorithm`: an explanatory algorithm given by its gates.
* `ConsistentOn`, `ConsistentEverywhere`: Definition 3, on data and as printed.
* `GateAlgorithm.relabel`, `Mapping.relabel`, `ConsistentOn.relabel`: renaming the values of one
  variable turns a consistent mapping into another consistent mapping. This is why the paper
  ignores value relabelings when it counts interpretations (Section 3).
-/

namespace Identifiability

variable {N : Type*} {ι : Type*} {Val : ι → Type*}

/-- A **mapping** `τ` between neurons `N` and the high-level variables `ι` (Definition 2). Each
high-level variable `A_j` has a group of neurons `V_j` and a read-out map
`τ_j : ℝ^{|V_j|} → Val(A_j)`. Each read-out map is surjective. -/
structure Mapping (N : Type*) (ι : Type*) (Val : ι → Type*) where
  /-- The group of neurons `V_j` of the high-level variable `j`. -/
  group : ι → Set N
  /-- The read-out map `τ_j`, from activations of the group to values of the variable. -/
  read : ∀ j, (group j → ℝ) → Val j
  /-- Every read-out map is surjective: every high-level value is realized. -/
  read_surjective : ∀ j, Function.Surjective (read j)

namespace Mapping

/-- The value that `τ_j` reads off a full activation vector `h`: apply `τ_j` to the activations
of the group `V_j`. -/
def value (τ : Mapping N ι Val) (j : ι) (h : N → ℝ) : Val j :=
  τ.read j fun n ↦ h n

/-- The **disjointness assumption** of Section 2.3: distinct high-level variables use disjoint
groups of neurons. The paper notes that interchange intervention accuracy assumes it. -/
def IsDisjoint (τ : Mapping N ι Val) : Prop :=
  Pairwise fun j k ↦ Disjoint (τ.group j) (τ.group k)

end Mapping

/-- An **explanatory algorithm given by gates**. Each high-level variable `j` has a set of parents
and a gate that computes its value from the values of the parents. The gate takes the values of
all variables but reads only the parents (`gate_local`). A variable with no parents is an input
of the algorithm; its gate is a constant and plays no role. -/
structure GateAlgorithm (ι : Type*) (Val : ι → Type*) where
  /-- The parents `PA_j` of each variable. -/
  parents : ι → Set ι
  /-- The gate of each variable: its value as a function of the other variables' values. -/
  gate : ∀ j, (∀ p, Val p) → Val j
  /-- Each gate reads only the parents of its variable. -/
  gate_local : ∀ j (a b : ∀ p, Val p), (∀ p ∈ parents j, a p = b p) → gate j a = gate j b

/-- **Definition 3, on data.** The mapping `τ` is consistent with the algorithm `A` on the set of
network states `states` when, in every state `h` and for every variable `j` that has parents,
reading `j` gives the value of `j`'s gate on the read values of the other variables. This is the
check of the paper's interpretation search (Section 3), where the states are the network's
activations on the data. -/
def ConsistentOn (A : GateAlgorithm ι Val) (τ : Mapping N ι Val) (states : Set (N → ℝ)) : Prop :=
  ∀ h ∈ states, ∀ j, (A.parents j).Nonempty →
    τ.value j h = A.gate j fun p ↦ τ.value p h

/-- **Definition 3, as printed.** Here `nn j h` is the network's computation of the group `V_j`
from the activations `h` of the parents' groups (the arrow `NN` of the paper's square). The
mapping is consistent when the square commutes for every activation vector `h`, whether or not
the data ever produce it. -/
def ConsistentEverywhere (A : GateAlgorithm ι Val) (τ : Mapping N ι Val)
    (nn : ∀ j, (N → ℝ) → (τ.group j → ℝ)) : Prop :=
  ∀ j, (A.parents j).Nonempty → ∀ h : N → ℝ,
    τ.read j (nn j h) = A.gate j fun p ↦ τ.value p h

/-- The printed form implies the form on data, for states that the network computes: in such a
state `h`, the group of each variable with parents holds `nn j h`. -/
theorem ConsistentEverywhere.consistentOn {A : GateAlgorithm ι Val} {τ : Mapping N ι Val}
    {nn : ∀ j, (N → ℝ) → (τ.group j → ℝ)} (hc : ConsistentEverywhere A τ nn)
    {states : Set (N → ℝ)}
    (hnet : ∀ h ∈ states, ∀ j, (A.parents j).Nonempty → (fun n : τ.group j ↦ h n) = nn j h) :
    ConsistentOn A τ states := by
  intro h hh j hj
  rw [Mapping.value, hnet h hh j hj]
  exact hc j hj h

/-! ## Relabeling the values of one variable -/

section Relabel

variable [DecidableEq ι]

/-- **Relabel** the values of the variable `k` by the bijection `e`. Every value of `k` passes
through `e`, so `k`'s gate is followed by `e` and every gate that reads `k` first undoes `e`. -/
def GateAlgorithm.relabel (A : GateAlgorithm ι Val) (k : ι) (e : Val k ≃ Val k) :
    GateAlgorithm ι Val where
  parents := A.parents
  gate j a :=
    let a' : ∀ p, Val p := Function.update a k (e.symm (a k))
    if h : j = k then h ▸ e (h ▸ A.gate j a') else A.gate j a'
  gate_local j a b hab := by
    have hupd : ∀ p ∈ A.parents j, Function.update a k (e.symm (a k)) p =
        Function.update b k (e.symm (b k)) p := by
      intro p hp
      by_cases hpk : p = k
      · subst hpk; simp [hab p hp]
      · simp [Function.update_of_ne hpk, hab p hp]
    simp only [A.gate_local j _ _ hupd]

/-- Relabel the read-out of the variable `k` by the bijection `e`. -/
def Mapping.relabel (τ : Mapping N ι Val) (k : ι) (e : Val k ≃ Val k) : Mapping N ι Val where
  group := τ.group
  read j f := if h : j = k then h ▸ e (h ▸ τ.read j f) else τ.read j f
  read_surjective j := by
    by_cases h : j = k
    · subst h
      intro v
      obtain ⟨f, hf⟩ := τ.read_surjective j (e.symm v)
      exact ⟨f, by simp [hf]⟩
    · simpa [h] using τ.read_surjective j

omit [DecidableEq ι] in
/-- Reading through the relabeled mapping: the variable `k` is read through `e`. -/
theorem Mapping.relabel_value_self (τ : Mapping N ι Val) [DecidableEq ι] (k : ι)
    (e : Val k ≃ Val k) (h : N → ℝ) : (τ.relabel k e).value k h = e (τ.value k h) := by
  simp [Mapping.relabel, Mapping.value]

omit [DecidableEq ι] in
/-- Reading through the relabeled mapping: the other variables are read as before. -/
theorem Mapping.relabel_value_ne (τ : Mapping N ι Val) [DecidableEq ι] {k j : ι} (hj : j ≠ k)
    (e : Val k ≃ Val k) (h : N → ℝ) : (τ.relabel k e).value j h = τ.value j h := by
  simp [Mapping.relabel, Mapping.value, hj]

/-- Undoing the relabeling on the read values gives back the original read values. -/
theorem Mapping.update_relabel_value (τ : Mapping N ι Val) (k : ι) (e : Val k ≃ Val k)
    (h : N → ℝ) :
    Function.update (fun p ↦ (τ.relabel k e).value p h) k
      (e.symm ((τ.relabel k e).value k h)) = fun p ↦ τ.value p h := by
  funext p
  by_cases hp : p = k
  · subst hp; simp [Mapping.relabel_value_self]
  · simp [Function.update_of_ne hp, Mapping.relabel_value_ne τ hp]

/-- **Relabeling preserves consistency.** If `τ` is consistent with `A` on some states, then the
mapping that reads `k` through `e` is consistent with the algorithm whose gates are relabeled by
`e`. The paper's search ignores such relabelings to avoid trivial over-counting (Section 3). -/
theorem ConsistentOn.relabel {A : GateAlgorithm ι Val} {τ : Mapping N ι Val}
    {states : Set (N → ℝ)} (hc : ConsistentOn A τ states) (k : ι) (e : Val k ≃ Val k) :
    ConsistentOn (A.relabel k e) (τ.relabel k e) states := by
  intro h hh j hj
  simp only [GateAlgorithm.relabel, Mapping.update_relabel_value]
  by_cases hjk : j = k
  · subst hjk
    simp [Mapping.relabel_value_self, hc h hh j hj]
  · simp [hjk, Mapping.relabel_value_ne τ hjk, hc h hh j hj]

end Relabel

end Identifiability
