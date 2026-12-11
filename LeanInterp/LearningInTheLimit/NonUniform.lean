import LeanInterp.LearningInTheLimit.Closure

/-!
# Non-uniform contrastive generation

Paper: Li, Han, Jiang, Gao, arXiv 2605.06211, Definition 6.2 (second half) and Theorem 6.7.

**Plain intuition.** In uniform generation one number `d` works for every target. In
**non-uniform** generation each target `h` has its own number `d_h`, but one generator serves all
targets. Theorem 6.7 says this happens exactly when the class is an increasing union of classes of
finite contrastive closure dimension. The generator guesses a level `m` of the chain from the
number of distinct pairs seen and defers to the uniform generator of that level. As more pairs
arrive, the guess climbs, and for each target it eventually lands on a level that contains it and
whose sample complexity has been reached.

## Main declarations

* `CtrGenerator.NonUniformFor G S`: the generator works for `S` with some `d_S`.
* `NonUniformlyCtrGeneratable C`: Definition 6.2.
* `nonUniformlyCtrGeneratable_iff`: Theorem 6.7.
-/

namespace LeanInterp.LearningInTheLimit

variable {X : Type*}

/-- `G` works for the target `S` with some sample complexity `d_S` (Definition 6.2): for every
sequence of pairs that all cross `S`, once `d_S` distinct pairs have appeared, the output is a
positive of `S` not yet seen. -/
def CtrGenerator.NonUniformFor (G : CtrGenerator X) (S : Set X) : Prop :=
  ∃ d : ℕ, ∀ P : ℕ → Sym2 X, (∀ t, Crosses S (P t)) → ∀ n : ℕ,
    (d : ℕ∞) ≤ (listPairs (streamPrefix P n)).encard → G (streamPrefix P n) ∈ S \ seenPoints P n

/-- A class is **non-uniformly contrastively generatable** if one generator works for every
member, each with its own sample complexity (Definition 6.2). -/
def NonUniformlyCtrGeneratable (C : Set (Set X)) : Prop :=
  ∃ G : CtrGenerator X, ∀ S ∈ C, G.NonUniformFor S

/-- The number of distinct pairs in a list. -/
noncomputable def distinctCount (l : List (Sym2 X)) : ℕ := by
  classical exact l.toFinset.card

/-- The distinct count is the cardinality of the set of distinct pairs. -/
theorem distinctCount_eq (l : List (Sym2 X)) :
    (distinctCount l : ℕ∞) = (listPairs l).encard := by
  classical
  have : ((l.toFinset : Finset (Sym2 X)) : Set (Sym2 X)) = listPairs l := by
    ext p; simp [listPairs]
  rw [← this, Set.encard_coe_eq_coe_finsetCard]
  simp [distinctCount]

/-- **Theorem 6.7 (non-uniform contrastive generation).** A class is non-uniformly contrastively
generatable if and only if it is the union of an increasing chain of classes of finite contrastive
closure dimension. -/
theorem nonUniformlyCtrGeneratable_iff [Nonempty X] {C : Set (Set X)} :
    NonUniformlyCtrGeneratable C ↔
      ∃ H : ℕ → Set (Set X), Monotone H ∧ (⋃ m, H m) = C ∧ ∀ m, closureDim (H m) < ⊤ := by
  classical
  constructor
  · rintro ⟨G, hG⟩
    choose d hd using hG
    refine ⟨fun m => {S | ∃ h : S ∈ C, d S h ≤ m}, ?_, ?_, ?_⟩
    · intro m m' hm S ⟨h, hS⟩
      exact ⟨h, hS.trans hm⟩
    · ext S
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨d S h, h, le_rfl⟩⟩
    · intro m
      refine closureDim_lt_top_iff.2 ⟨G, m, ?_⟩
      intro S ⟨hS, hle⟩ P hP n hn
      exact hd S hS P hP n (le_trans (by exact_mod_cast hle) hn)
  · rintro ⟨H, hmono, hunion, hdim⟩
    choose G d hG using fun m => closureDim_lt_top_iff.1 (hdim m)
    refine ⟨fun l => G (Nat.findGreatest (fun m => d m ≤ distinctCount l) (distinctCount l)) l,
      fun S hS => ?_⟩
    rw [← hunion] at hS
    obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.1 hS
    refine ⟨max m₀ (d m₀), fun P hP n hn => ?_⟩
    set l := streamPrefix P n with hl
    have hc : max m₀ (d m₀) ≤ distinctCount l := by
      have h2 : ((max m₀ (d m₀) : ℕ) : ℕ∞) ≤ (distinctCount l : ℕ∞) := by
        rw [distinctCount_eq]; exact hn
      exact_mod_cast h2
    have hpred : d m₀ ≤ distinctCount l := le_trans (le_max_right _ _) hc
    have hm₀le : m₀ ≤ distinctCount l := le_trans (le_max_left _ _) hc
    set m := Nat.findGreatest (fun m => d m ≤ distinctCount l) (distinctCount l) with hm
    have hspec : d m ≤ distinctCount l :=
      Nat.findGreatest_spec (P := fun m => d m ≤ distinctCount l) hm₀le hpred
    have hge : m₀ ≤ m := Nat.le_findGreatest hm₀le hpred
    refine hG m S (hmono hge hm₀) P hP n ?_
    rw [← distinctCount_eq]
    exact_mod_cast hspec

end LeanInterp.LearningInTheLimit
