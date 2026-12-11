import Mathlib

/-!
# Spectra as unordered lists, and the optimal matching distance

Paper: Dhor and Chen, arXiv 2608.10172, Definition 3.3, Remark 6.2 and Lemma 6.7.

**The idea.** The eigenvalues of a matrix form a multiset. No procedure can recover a labelling
of them, so two spectra are compared up to relabelling. Write both spectra as lists `a` and `b`
of length `N`. Pair them by a permutation `π`, and charge the pairing its worst gap
`max_k |a k - b (π k)|`. The **optimal matching distance** is the cheapest pairing
(Lemma 6.7, the left side of (53); the paper also calls it the Wasserstein-∞ or Hungarian
distance). Definition 3.3 and every eigenvalue bound of the paper are stated in it.

## Main declarations

* `matchingCost`, `matchingDistance`: the cost of one pairing, and of the best one.
* `matchingDistance_triangle`: the triangle inequality, used by the minimax bound (Theorem 7.1).
* `matchingDistance_comp_perm`: relabelling either list leaves the distance unchanged.
* `IsEigenvalueTuple`, `exists_isEigenvalueTuple`: a list of the `N` eigenvalues of a complex
  `N × N` matrix with multiplicity, and its existence.
-/

namespace LeanInterp.SpectralIdentifiability

open Matrix Polynomial

variable {N : ℕ}

/-- **The cost of one pairing.** Pair `a k` with `b (π k)` and take the worst gap. -/
noncomputable def matchingCost (a b : Fin N → ℂ) (π : Equiv.Perm (Fin N)) : ℝ :=
  ⨆ k, ‖a k - b (π k)‖

/-- **The optimal matching distance** (Lemma 6.7, the left side of (53)). The cost of the best
pairing of the two lists. It ignores the order of either list. -/
noncomputable def matchingDistance (a b : Fin N → ℂ) : ℝ :=
  ⨅ π : Equiv.Perm (Fin N), matchingCost a b π

/-- The cost of a pairing is a largest distance, so it is non-negative. -/
theorem matchingCost_nonneg (a b : Fin N → ℂ) (π : Equiv.Perm (Fin N)) :
    0 ≤ matchingCost a b π :=
  Real.iSup_nonneg fun _ => norm_nonneg _

/-- Every gap of a pairing is at most its cost. -/
theorem norm_sub_le_matchingCost (a b : Fin N → ℂ) (π : Equiv.Perm (Fin N)) (k : Fin N) :
    ‖a k - b (π k)‖ ≤ matchingCost a b π :=
  le_ciSup (f := fun k => ‖a k - b (π k)‖) (Finite.bddAbove_range _) k

/-- A pairing costs at most `r` exactly when every gap is at most `r` (for `r ≥ 0`). -/
theorem matchingCost_le_iff {a b : Fin N → ℂ} {π : Equiv.Perm (Fin N)} {r : ℝ} (hr : 0 ≤ r) :
    matchingCost a b π ≤ r ↔ ∀ k, ‖a k - b (π k)‖ ≤ r := by
  refine ⟨fun h k => (norm_sub_le_matchingCost a b π k).trans h, fun h => ?_⟩
  rcases isEmpty_or_nonempty (Fin N) with hN | hN
  · simp [matchingCost, hr]
  · exact ciSup_le h

/-- The best pairing costs at most any given pairing. -/
theorem matchingDistance_le (a b : Fin N → ℂ) (π : Equiv.Perm (Fin N)) :
    matchingDistance a b ≤ matchingCost a b π :=
  ciInf_le ⟨0, fun _ ⟨σ, hσ⟩ => hσ ▸ matchingCost_nonneg a b σ⟩ π

/-- **An optimal pairing exists.** There are finitely many permutations. -/
theorem exists_matchingDistance_eq (a b : Fin N → ℂ) :
    ∃ π, matchingDistance a b = matchingCost a b π := by
  obtain ⟨π, hπ⟩ := exists_eq_ciInf_of_finite (f := matchingCost a b)
  exact ⟨π, hπ.symm⟩

/-- The optimal matching distance is non-negative. -/
theorem matchingDistance_nonneg (a b : Fin N → ℂ) : 0 ≤ matchingDistance a b := by
  obtain ⟨π, hπ⟩ := exists_matchingDistance_eq a b
  exact hπ ▸ matchingCost_nonneg a b π

/-- To bound the distance by `r`, it suffices to exhibit one pairing whose gaps are all at most
`r`. -/
theorem matchingDistance_le_of_forall {a b : Fin N → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (π : Equiv.Perm (Fin N)) (h : ∀ k, ‖a k - b (π k)‖ ≤ r) : matchingDistance a b ≤ r :=
  (matchingDistance_le a b π).trans ((matchingCost_le_iff hr).2 h)

/-- **A small distance gives a good pairing.** If the distance is at most `r`, some pairing has
every gap at most `r`. -/
theorem exists_perm_of_matchingDistance_le {a b : Fin N → ℂ} {r : ℝ}
    (h : matchingDistance a b ≤ r) : ∃ π : Equiv.Perm (Fin N), ∀ k, ‖a k - b (π k)‖ ≤ r := by
  obtain ⟨π, hπ⟩ := exists_matchingDistance_eq a b
  exact ⟨π, fun k => (norm_sub_le_matchingCost a b π k).trans (hπ ▸ h)⟩

/-- A tuple is at matching distance `0` from itself: pair each entry with itself. -/
theorem matchingDistance_self (a : Fin N → ℂ) : matchingDistance a a = 0 :=
  le_antisymm (matchingDistance_le_of_forall le_rfl 1 (fun k => by simp))
    (matchingDistance_nonneg a a)

/-- **Symmetry.** Pairing `a` with `b` by `π` is pairing `b` with `a` by `π⁻¹`. -/
theorem matchingDistance_comm (a b : Fin N → ℂ) : matchingDistance a b = matchingDistance b a := by
  have key : ∀ a b : Fin N → ℂ, matchingDistance a b ≤ matchingDistance b a := by
    intro a b
    obtain ⟨π, hπ⟩ := exists_perm_of_matchingDistance_le (le_refl (matchingDistance b a))
    refine matchingDistance_le_of_forall (matchingDistance_nonneg b a) π.symm fun k => ?_
    simpa [norm_sub_rev] using hπ (π.symm k)
  exact le_antisymm (key a b) (key b a)

/-- **The triangle inequality.** Compose a pairing of `a` with `b` and a pairing of `b` with
`c`. The minimax bound (Theorem 7.1) uses it in the two-point argument. -/
theorem matchingDistance_triangle (a b c : Fin N → ℂ) :
    matchingDistance a c ≤ matchingDistance a b + matchingDistance b c := by
  obtain ⟨π, hπ⟩ := exists_perm_of_matchingDistance_le (le_refl (matchingDistance a b))
  obtain ⟨σ, hσ⟩ := exists_perm_of_matchingDistance_le (le_refl (matchingDistance b c))
  refine matchingDistance_le_of_forall
    (add_nonneg (matchingDistance_nonneg a b) (matchingDistance_nonneg b c)) (π.trans σ)
    fun k => ?_
  calc ‖a k - c (σ (π k))‖ ≤ ‖a k - b (π k)‖ + ‖b (π k) - c (σ (π k))‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add (hπ k) (hσ (π k))

/-- **Relabelling the first list changes nothing.** -/
theorem matchingDistance_comp_perm_left (a b : Fin N → ℂ) (σ : Equiv.Perm (Fin N)) :
    matchingDistance (a ∘ σ) b = matchingDistance a b := by
  have key : ∀ (a : Fin N → ℂ) (σ : Equiv.Perm (Fin N)),
      matchingDistance (a ∘ σ) b ≤ matchingDistance a b := by
    intro a σ
    obtain ⟨π, hπ⟩ := exists_perm_of_matchingDistance_le (le_refl (matchingDistance a b))
    exact matchingDistance_le_of_forall (matchingDistance_nonneg a b) (σ.trans π)
      fun k => hπ (σ k)
  refine le_antisymm (key a σ) ?_
  have h := key (a ∘ σ) σ.symm
  simpa [Function.comp_def] using h

/-- **Relabelling the second list changes nothing.** -/
theorem matchingDistance_comp_perm_right (a b : Fin N → ℂ) (σ : Equiv.Perm (Fin N)) :
    matchingDistance a (b ∘ σ) = matchingDistance a b := by
  rw [matchingDistance_comm, matchingDistance_comp_perm_left, matchingDistance_comm]

/-! ## Eigenvalue lists of a matrix -/

/-- **A list of the eigenvalues of `A` with multiplicity.** The list `a` of length `N` holds the
roots of the characteristic polynomial, each as often as its multiplicity. -/
def IsEigenvalueTuple {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (a : Fin N → ℂ) : Prop :=
  Multiset.map a Finset.univ.val = A.charpoly.roots

/-- The characteristic polynomial of a complex `n × n` matrix has `n` roots with multiplicity. -/
theorem card_roots_charpoly {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    Multiset.card A.charpoly.roots = Fintype.card n := by
  rw [← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots, charpoly_natDegree_eq_dim]

/-- **Every complex matrix has an eigenvalue list.** List the roots of the characteristic
polynomial in any order. -/
theorem exists_isEigenvalueTuple {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (hN : Fintype.card n = N) : ∃ a : Fin N → ℂ, IsEigenvalueTuple A a := by
  set l := A.charpoly.roots.toList with hl
  have hlen : l.length = N := by rw [hl, Multiset.length_toList, card_roots_charpoly, hN]
  refine ⟨fun k => l.get (Fin.cast hlen.symm k), ?_⟩
  have hfin : (Finset.univ : Finset (Fin N)).val.map (fun k => l.get (Fin.cast hlen.symm k)) =
      (Finset.univ : Finset (Fin l.length)).val.map l.get := by
    rw [← Multiset.map_univ_val_equiv (finCongr hlen.symm), Multiset.map_map]
    rfl
  rw [IsEigenvalueTuple, hfin, Fin.univ_val_map, List.ofFn_get, hl, Multiset.coe_toList]

/-- **Each entry of an eigenvalue list is an eigenvalue.** -/
theorem IsEigenvalueTuple.isRoot {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    {a : Fin N → ℂ} (h : IsEigenvalueTuple A a) (k : Fin N) : A.charpoly.IsRoot (a k) := by
  have hmem : a k ∈ A.charpoly.roots := h ▸ Multiset.mem_map_of_mem a (Finset.mem_univ_val k)
  exact (mem_roots (A.charpoly_monic.ne_zero)).1 hmem

end LeanInterp.SpectralIdentifiability
