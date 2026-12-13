import LeanInterp.CategoricalPhenomenology.Examples

/-!
# The total category of the threshold family (Prentner, Sections 3.2.3 and 3.2.4)

Section 3.2.3 says that the cliques, "parameterized by the similarity threshold", yield "a
filtered category". Section 3.2.4 locates "the colimit" where `β₀` falls to `1`. Both sentences
have two readings, and this file proves what each reading gives.

* **One category per threshold.** The inclusion category at a threshold is filtered, and has a
  colimit, only when the graph is complete (`isFiltered_iff_eq_top`, `hasColimit_id_iff_eq_top`).
* **The total category.** Its objects are pairs of a threshold `τ ∈ [-1, 1]` and a nonempty
  clique at `τ`. A pair lies below another when the second has a lower threshold and a larger
  clique. At `τ = -1` the graph is complete, so all states form one clique, and that object lies
  above every other. Hence the total category is filtered and has a colimit for every embedding
  (`ThresholdClique.isFiltered`). Its colimit always sits at `τ = -1`
  (`ThresholdClique.colimit_threshold`), whatever the data, so it does not mark where `β₀`
  reaches `1`.
* **A colimit outside the category.** In a cocomplete category such as topological spaces, the
  cliques glue to the clique complex at every threshold. It is connected exactly when the
  inclusion category is, that is, when `β₀ = 1` (`isConnected_iff_connected`). Under this reading
  the paper's marker is right.

## Main declarations

* `ThresholdClique`: the objects of the total category, with its order.
* `ThresholdClique.whole`, `ThresholdClique.isTerminalWhole`: the clique of all states at `-1`.
* `ThresholdClique.isFiltered`, `ThresholdClique.colimit_threshold`.
* `plane_total_filtered`, `plane_total_colimit`, `pathGraph_inclusion_connected`: the three
  vectors in the plane under each reading.
-/

namespace LeanInterp.CategoricalPhenomenology

open CategoryTheory Limits

variable {S E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An object of the **total category** of the threshold family: a threshold in `[-1, 1]`, the
range of Section 3.2.2, together with a nonempty clique of the similarity graph at that
threshold. -/
structure ThresholdClique (φ : S → E) where
  /-- The similarity threshold `τ`. -/
  threshold : Set.Icc (-1 : ℝ) 1
  /-- A nonempty clique of `G_sim(τ)`. -/
  clique : Clique (simGraph φ threshold)

namespace ThresholdClique

variable {φ : S → E}

/-- A pair `(τ, s)` lies below `(τ', t)` when `τ' ≤ τ` and `s ⊆ t`. Lowering the threshold only
adds edges, so this composes the inclusion functors of Eq. 3.2 with the inclusions at each
threshold. As a preorder, it is a category with at most one morphism between two objects. -/
instance : Preorder (ThresholdClique φ) where
  le a b := (b.threshold : ℝ) ≤ a.threshold ∧ a.clique.verts ⊆ b.clique.verts
  le_refl _ := ⟨le_rfl, Finset.Subset.refl _⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₂.1.trans h₁.1, h₁.2.trans h₂.2⟩

/-- The order of the total category, spelled out. -/
theorem le_iff {a b : ThresholdClique φ} :
    a ≤ b ↔ (b.threshold : ℝ) ≤ a.threshold ∧ a.clique.verts ⊆ b.clique.verts :=
  Iff.rfl

variable [Finite S] [Nonempty S]

/-- The object at threshold `-1` whose clique is every state. Every cosine similarity is at
least `-1`, so the graph there is complete and all states form a clique. -/
noncomputable def whole : ThresholdClique φ :=
  let _ := Fintype.ofFinite S
  { threshold := ⟨-1, le_rfl, by norm_num⟩
    clique := ⟨Finset.univ, Finset.univ_nonempty, by
      rw [simGraph_eq_top φ (le_refl (-1 : ℝ))]
      simp⟩ }

/-- Every object lies below `whole`: its threshold is at least `-1`, and its clique is a set of
states. -/
theorem le_whole (a : ThresholdClique φ) : a ≤ whole :=
  let _ := Fintype.ofFinite S
  ⟨a.threshold.property.1, Finset.subset_univ _⟩

/-- `whole` is a terminal object of the total category. -/
noncomputable def isTerminalWhole : IsTerminal (whole : ThresholdClique φ) :=
  IsTerminal.ofUniqueHom (fun a => homOfLE (le_whole a)) fun _ _ => Subsingleton.elim _ _

/-- **The total category is filtered, for every embedding** (Section 3.2.3). A category with a
terminal object is filtered. So under this reading the paper's "filtered category" is true, and
it holds whatever the data. -/
theorem isFiltered : IsFiltered (ThresholdClique φ) :=
  IsFiltered.of_isTerminal _ isTerminalWhole

/-- The identity diagram of the total category has a colimit: the terminal object `whole`. -/
noncomputable instance hasColimit_id : HasColimit (𝟭 (ThresholdClique φ)) :=
  ⟨⟨{ cocone := { pt := whole, ι := { app := fun a => homOfLE (le_whole a) } }
      isColimit := { desc := fun c => c.ι.app whole } }⟩⟩

/-- An object above every object has threshold `-1`. It must lie above `whole`, whose threshold
is `-1`, and no threshold is lower. -/
theorem threshold_eq_neg_one_of_forall_le {t : ThresholdClique φ} (ht : ∀ a, a ≤ t) :
    (t.threshold : ℝ) = -1 :=
  le_antisymm (ht whole).1 t.threshold.property.1

/-- **The colimit of the total category sits at `τ = -1`** (Section 3.2.4, Fig. 9). Every object
maps to the colimit, so the colimit has threshold `-1` for every embedding. It does not depend on
where `β₀` first reaches `1`. -/
theorem colimit_threshold :
    ((colimit (𝟭 (ThresholdClique φ))).threshold : ℝ) = -1 :=
  threshold_eq_neg_one_of_forall_le fun a => leOfHom (colimit.ι (𝟭 (ThresholdClique φ)) a)

end ThresholdClique

/-- **The three vectors in the plane, filteredness under both readings.** The total category is
filtered, while the inclusion category at `τ = 1/2` is not. -/
theorem plane_total_filtered :
    IsFiltered (ThresholdClique planeStates) ∧ ¬ IsFiltered (Clique (planeGraph (1 / 2))) :=
  ⟨ThresholdClique.isFiltered, pathGraph_not_filtered⟩

/-- **The three vectors in the plane, the colimit of the total category.** At `τ = 1/2` the graph
is already connected, `β₀ = 1`, but the colimit of the total category sits at `τ = -1`. -/
theorem plane_total_colimit :
    betti0 (planeGraph (1 / 2)) = 1 ∧
      ((colimit (𝟭 (ThresholdClique planeStates))).threshold : ℝ) = -1 :=
  ⟨pathGraph_betti0, ThresholdClique.colimit_threshold⟩

/-- **The three vectors in the plane, the ambient reading.** At `τ = 1/2` the inclusion category
is connected, as `β₀ = 1` says, although it has no colimit of its own. -/
theorem pathGraph_inclusion_connected :
    IsConnected (Clique (planeGraph (1 / 2))) ∧ ¬ HasColimit (𝟭 (Clique (planeGraph (1 / 2)))) :=
  ⟨isConnected_iff_connected.mpr pathGraph_connected, pathGraph_no_colimit⟩

end LeanInterp.CategoricalPhenomenology
