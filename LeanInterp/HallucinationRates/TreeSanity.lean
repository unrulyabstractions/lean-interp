import LeanInterp.HallucinationRates.TreeAdversary

/-!
# Sanity checks for the tree collection

The separation of Theorem 1.1 would be empty if the collection `C₀` were degenerate. We check
that its languages are infinite (the paper requires every language to be infinite), and that
different paths give different languages, so `C₀` has as many members as there are infinite paths
(uncountably many).

## Main declarations

* `rayLanguage_infinite`: every language of `C₀` is infinite.
* `rayLanguage_injective`: distinct paths give distinct languages.
* `treeCollection_not_countable`: `C₀` is uncountable.
-/

namespace LeanInterp.HallucinationRates

/-- A path language contains the first string of each node on the path. -/
theorem mk_mem_rayLanguage (P : ℕ → Bool) (k : ℕ) : (pathPrefix P k, 0) ∈ rayLanguage P :=
  ⟨by simp, by simp⟩

/-- Every language of `C₀` is infinite, as the paper requires. -/
theorem rayLanguage_infinite (P : ℕ → Bool) : (rayLanguage P).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k => (pathPrefix P k, 0))
    (fun a b h => ?_) (mk_mem_rayLanguage P)
  have := congrArg (fun x => x.1.length) h
  simpa using this

/-- Different infinite paths give different languages. -/
theorem rayLanguage_injective : Function.Injective rayLanguage := by
  intro P P' h
  funext k
  have hm : (pathPrefix P (k + 1), 0) ∈ rayLanguage P' := h ▸ mk_mem_rayLanguage P (k + 1)
  have h1 : pathPrefix P (k + 1) = pathPrefix P' (k + 1) := by
    simpa using hm.1
  unfold pathPrefix at h1
  rw [List.map_inj_left] at h1
  exact h1 k (by simp)

/-- The collection `C₀` is uncountable, since it is indexed injectively by the infinite
paths `ℕ → Bool`. -/
theorem treeCollection_not_countable : ¬ treeCollection.Countable := by
  intro hc
  have : Countable treeCollection := hc.to_subtype
  have hcnt : Countable (ℕ → Bool) :=
    Function.Injective.countable (f := fun P => (⟨rayLanguage P, P, rfl⟩ : treeCollection))
      fun P P' h => rayLanguage_injective (congrArg Subtype.val h)
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf fun k => !(f k k)
  have := congrFun hn n
  cases h : f n n <;> simp [h] at this

end LeanInterp.HallucinationRates
