import LeanInterp.GradientLearning.GradientDescentFunctor

/-!
# Neural networks as parametrised functions (Fong, Spivak and Tuyéras, Section IV)

A **layer** of type `(m, n)` is a set `C` of connections between `m` input nodes and `n` output
nodes. Once we fix an activation function `σ`, the layer is a parametrised function
`ℝ^(|C| + n) × ℝ^m → ℝ^n`. The parameters are one weight for each connection and one bias for
each output node. Output node `j` is `σ (∑_{(i,j) ∈ C} w_{ji} a_i + b_j)`.

A **neural network** is a sequence of layers, and concatenation of networks is composition.
This gives the functor `NNet → Para` of Proposition IV.2. Composed with gradient descent
(`EuclidPara.gradientDescent`) it turns a network into a learner, compositionally.

* `euclidean n`: the space `ℝⁿ`.
* `layerMap σ C`: the parametrised function of a layer (Proposition IV.2).
* `NNet`, `NNet.append`: networks and concatenation (Definition IV.1).
* `NNet.paraMap`: the parametrised function of a network.
* `NNet.paraMap_append`: concatenation goes to composition (Proposition IV.2).
* `NNet.learner_append`: and so a concatenated network trains as the composite of the learners.
-/

open scoped ContDiff

namespace LeanInterp.GradientLearning

open WithLp

/-- The Euclidean space `ℝⁿ`. -/
noncomputable abbrev euclidean (n : ℕ) : Euclid := Euclid.of (EuclideanSpace ℝ (Fin n))

/-- The parameters of a layer with connections `C` and `n` output nodes: one weight for each
connection and one bias for each output node. -/
noncomputable abbrev layerParam {m n : ℕ} (C : Finset (Fin m × Fin n)) : Euclid :=
  Euclid.of (EuclideanSpace ℝ (↥C ⊕ Fin n))

/-- The value of output node `j` of a layer: `σ (∑_{(i,j) ∈ C} w_{ji} a_i + b_j)`. -/
noncomputable def layerOutput {m n : ℕ} (σ : ℝ → ℝ) (C : Finset (Fin m × Fin n))
    (w : EuclideanSpace ℝ (↥C ⊕ Fin n)) (a : EuclideanSpace ℝ (Fin m)) (j : Fin n) : ℝ :=
  σ ((∑ c : ↥C, if c.val.2 = j then w (Sum.inl c) * a c.val.1 else 0) + w (Sum.inr j))

/-- The coordinate of a layer's parameters, as a continuous linear map. -/
noncomputable abbrev projP {m n : ℕ} {C : Finset (Fin m × Fin n)} (i : ↥C ⊕ Fin n) :
    EuclideanSpace ℝ (↥C ⊕ Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i

/-- The coordinate of an input vector, as a continuous linear map. -/
noncomputable abbrev projA {m : ℕ} (i : Fin m) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

/-- **The parametrised function of a layer** (Section IV, Proposition IV.2). The activation
function `σ` must be smooth. -/
noncomputable def layerMap {m n : ℕ} (σ : ℝ → ℝ) (hσ : ContDiff ℝ ∞ σ)
    (C : Finset (Fin m × Fin n)) : ParaMap (euclidean m) (euclidean n) where
  Param := layerParam C
  map := ⟨fun x ↦ toLp 2 (layerOutput σ C x.fst x.snd), by
    refine contDiff_euclidean.2 fun j ↦ ?_
    unfold layerOutput
    refine hσ.comp (ContDiff.add (ContDiff.sum fun c _ ↦ ?_) ?_)
    · split_ifs
      · exact ((projP (Sum.inl c)).contDiff.comp contDiff_fst').mul
          ((projA c.val.1).contDiff.comp contDiff_snd')
      · exact contDiff_const
    · exact (projP (Sum.inr j)).contDiff.comp contDiff_fst'⟩

/-- **Neural networks** (Definition IV.1): a sequence of layers of matching types. -/
inductive NNet : ℕ → ℕ → Type
  /-- The network with no layers. -/
  | nil (n : ℕ) : NNet n n
  /-- A first layer with connections `C`, followed by a network. -/
  | layer {m k n : ℕ} (C : Finset (Fin m × Fin k)) (rest : NNet k n) : NNet m n

namespace NNet

/-- **Concatenation** of networks (Definition IV.1): the composition of the category `NNet`. -/
def append {m k n : ℕ} : NNet m k → NNet k n → NNet m n
  | nil _, N => N
  | layer C rest, N => layer C (rest.append N)

/-- **The parametrised function of a network** (Proposition IV.2): the composite of the
parametrised functions of its layers. -/
noncomputable def paraMap (σ : ℝ → ℝ) (hσ : ContDiff ℝ ∞ σ) :
    {m n : ℕ} → NNet m n → ParaMap (euclidean m) (euclidean n)
  | _, _, nil n => ParaMap.id (euclidean n)
  | _, _, layer C rest => (layerMap σ hσ C).comp (rest.paraMap σ hσ)

/-- **Concatenation goes to composition** (Proposition IV.2). The parametrised function of
`N ++ N'` is `N ∗ N'`, up to reparametrisation. -/
theorem paraMap_append (σ : ℝ → ℝ) (hσ : ContDiff ℝ ∞ σ) {m k n : ℕ} (N : NNet m k)
    (N' : NNet k n) :
    ((N.append N').paraMap σ hσ).Equiv ((N.paraMap σ hσ).comp (N'.paraMap σ hσ)) := by
  induction N with
  | nil n => exact (ParaMap.id_comp_equiv _).symm
  | layer C rest ih =>
    exact (ParaMap.comp_congr (ParaMap.Equiv.refl _) (ih N')).trans
      (ParaMap.comp_assoc_equiv _ _ _).symm

/-- **A network is trained compositionally.** The learner of a concatenation of networks is the
composite of the learners of the two parts: backpropagation through the layers (Section IV and
Theorem III.2). -/
theorem learner_append (e : ErrorFn) (ε : ℝ) (σ : ℝ → ℝ) (hσ : ContDiff ℝ ∞ σ) {m k n : ℕ}
    (N : NNet m k) (N' : NNet k n) :
    (((N.append N').paraMap σ hσ).learner e ε).Equiv
      (((N.paraMap σ hσ).learner e ε).comp ((N'.paraMap σ hσ).learner e ε)) :=
  (ParaMap.learner_equiv e ε (paraMap_append σ hσ N N')).trans
    (ParaMap.learner_comp e ε _ _)

end NNet

end LeanInterp.GradientLearning
