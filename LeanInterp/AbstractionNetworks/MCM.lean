import Mathlib
import LeanInterp.CausalAbstraction.Recursive
import LeanInterp.CompositionalAbstraction.Semantics.FStoch

/-!
# Mixture causal models in category-theoretic form (D'Acunto, Di Lorenzo and Barbarossa, Section 5)

A **mixture causal model** (MCM, Definition 1) is a structural causal model whose mechanisms are
switched by hidden **activation variables**. A global variable `W` picks one of `w` causal graphs.
Local variables `L_1, …, L_u` pick a version of the mechanism of each endogenous variable. Once the
activation configuration `(r, h)` is fixed, the model is an ordinary acyclic structural causal model,
and its unique solution expresses the endogenous variables through the exogenous noise: the
**mixing function** `M_{r,h}`. The distribution of the endogenous variables is the convex
combination of the pushforwards of the noise distribution along the mixing functions, weighted by
the probability of each configuration (Equation 9).

Definition 2 reads an MCM as a functor from the index category `Ind = {I → I'}` to `CSprob`, the
category of convex spaces of probability distributions with affine maps. Definition 4 collects
these functors into a functor category; its morphisms are commuting squares.

## Encodings

* **Configurations.** A configuration is a pair `(r, h)` with `r ∈ [w]` and `h ∈ [k_1] × … × [k_u]`
  (`Config`). Its probability is `w_r Π_j υ_{j,h_j}` (`activationLaw`, the weights `p` of
  Equation 9); this builds the joint independence of the activation variables into the encoding.
* **Mixing functions through Geiger et al.** For a configuration and a noise value, the structural
  assignments form a causal model in the sense of Geiger et al. (`configModel`), recursive along
  the causal graph `D_r`. The mixing function is its unique solution (`mixingFunction`), so
  Equation (6) holds by construction (`mixingFunction_spec`).
* **`CSprob`.** Objects are measurable spaces; a morphism is a map between probability measures
  that preserves the binary convex combination of Equation (7). We drop the measurability of these
  maps (the paper's "affine measurable maps"), which no result here uses.
* **`Ind ⥤ CSprob`.** The index category with one arrow is Mathlib's `Fin 2` as a poset, so an
  MCM is an object of `ComposableArrows CSprob 1`, and Definition 4 is that functor category.

## Main declarations

* `MixtureCausalModel`: Definition 1.
* `MixtureCausalModel.activationLaw`, `configModel`, `mixingFunction`, `mixingFunction_spec`.
* `MixtureCausalModel.endogenousLaw`, `endogenousLaw_isProbability`: Equation (9).
* `CSprob`, `ProbabilityMeasure.cc`, `AffineProbMap`: the category `CSprob` and Equation (7).
* `MixtureFamily`, `MixtureFamily.toHom`, `MixtureFamily.toFunctor`: Definition 2.
* `MCMCategory`, `MCMCategory.square`: Definition 4 and the commuting square (10).
* `MixtureFamily.ofSCM`, `ofSCM_apply`: an SCM is an MCM with a single configuration.
* `MixtureFamily.channel`, `bind_channel`: the discrete case in Lorenz and Tull's Markov category
  `DStoch`.
-/

namespace AbstractionNetworks

open MeasureTheory CategoryTheory

/-! ## Definition 1 -/

/-- **Definition 1 (mixture causal model).** The endogenous variables are `X_0, …, X_{n-1}` with
value types `Val`; each has one exogenous noise variable with value type `Noise`. -/
structure MixtureCausalModel {n : ℕ} (Val : Fin n → Type) (Noise : Fin n → Type) where
  /-- The number `w` of causal graphs, the values of the global activation variable `W`. -/
  numGraphs : ℕ
  /-- The distribution `w ∈ Δ^w` of the global activation variable `W`. -/
  graphWeight : PMF (Fin numGraphs)
  /-- The number `u` of local activation variables. -/
  numLocal : ℕ
  /-- The number of values `k_j` of the local activation variable `L_j`. -/
  localCard : Fin numLocal → ℕ
  /-- The distribution `υ_j ∈ Δ^{k_j}` of the local activation variable `L_j`. -/
  localWeight : ∀ j, PMF (Fin (localCard j))
  /-- The surjective map `La : X → L`: the local activation variable that switches the mechanism
  of each endogenous variable. -/
  localOf : Fin n → Fin numLocal
  /-- Every local activation variable switches at least one mechanism. -/
  localOf_surjective : Function.Surjective localOf
  /-- The causal graph `D_r`: `parent r Y X` means that `Y` is a parent of `X` in `D_r`. -/
  parent : Fin numGraphs → Fin n → Fin n → Prop
  /-- Every causal graph is acyclic: the parent relation is well-founded. -/
  parent_wellFounded : ∀ r, WellFounded (parent r)
  /-- The structural assignment `f_{r,i,h_j}`: in graph `r`, with the local activation variable of
  `X` at value `h`, the value of `X` from the values of the other variables and its noise. -/
  assignment : Fin numGraphs → ∀ X, Fin (localCard (localOf X)) → (∀ Y, Val Y) → Noise X → Val X
  /-- The structural assignment of `X` in graph `r` reads only the parents of `X` in `D_r`
  (Equation 6). -/
  assignment_reads_parents : ∀ r X h (v v' : ∀ Y, Val Y) z,
    (∀ Y, parent r Y X → v Y = v' Y) → assignment r X h v z = assignment r X h v' z

/-- A probability mass function on a finite type sums to one as a finite sum. -/
theorem PMF.sum_fintype_eq_one {α : Type*} [Fintype α] (p : PMF α) : ∑ a, p a = 1 := by
  rw [← p.tsum_coe, tsum_fintype]

namespace MixtureCausalModel

variable {n : ℕ} {Val Noise : Fin n → Type} (M : MixtureCausalModel Val Noise)

/-- An **activation configuration** `(r, h)`: a causal graph and a value of every local activation
variable. -/
abbrev Config := Fin M.numGraphs × ∀ j, Fin (M.localCard j)

/-- The weights `p_{r,h} = w_r Π_j υ_{j,h_j}` of Equation (9) sum to one. -/
theorem sum_activationWeight :
    ∑ c : M.Config, M.graphWeight c.1 * ∏ j, M.localWeight j (c.2 j) = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Fintype.prod_sum (fun j k ↦ M.localWeight j k)]
  have hw : ∑ r, M.graphWeight r = 1 := PMF.sum_fintype_eq_one _
  have hl : ∀ j, ∑ k, M.localWeight j k = 1 := fun j ↦ PMF.sum_fintype_eq_one _
  simp [hw, hl]

/-- The joint law of the activation variables, with weights `p_{r,h} = w_r Π_j υ_{j,h_j}`
(Equation 9). The product form is the joint independence of `W, L_1, …, L_u`. -/
noncomputable def activationLaw : PMF M.Config :=
  PMF.ofFintype (fun c ↦ M.graphWeight c.1 * ∏ j, M.localWeight j (c.2 j)) M.sum_activationWeight

/-- For a configuration and a value `z` of the noise, the structural assignments form a causal
model in the sense of Geiger et al. (one mechanism per endogenous variable). -/
def configModel (c : M.Config) (z : ∀ X, Noise X) : CausalAbstraction.CausalModel Val :=
  ⟨fun X v ↦ M.assignment c.1 X (c.2 (M.localOf X)) v (z X)⟩

/-- The model of a configuration is recursive along its causal graph `D_r`. -/
theorem configModel_isRecursiveFor (c : M.Config) (z : ∀ X, Noise X) :
    (M.configModel c z).IsRecursiveFor (M.parent c.1) :=
  ⟨M.parent_wellFounded c.1, fun X v v' h ↦ M.assignment_reads_parents c.1 X _ v v' (z X) h⟩

variable [∀ X, Nonempty (Val X)]

/-- The **mixing function** `M_{r,h}`: the endogenous values as a function of the noise alone, in
the configuration `(r, h)`. It is the unique solution of the recursive model of the
configuration. -/
noncomputable def mixingFunction (c : M.Config) (z : ∀ X, Noise X) : ∀ X, Val X :=
  (M.configModel c z).solve

/-- **Equation (6).** The mixing function solves the structural equations of its configuration:
`X_i = f_{r,i,h_j}(P_i, Z_i)`. -/
theorem mixingFunction_spec (c : M.Config) (z : ∀ X, Noise X) (X : Fin n) :
    M.mixingFunction c z X =
      M.assignment c.1 X (c.2 (M.localOf X)) (M.mixingFunction c z) (z X) :=
  (M.configModel c z).solve_mem
    ((M.configModel c z).existsUnique_solution ⟨_, M.configModel_isRecursiveFor c z⟩).exists X

/-- The mixing function is the only solution of the structural equations of its configuration. -/
theorem eq_mixingFunction (c : M.Config) (z : ∀ X, Noise X) {v : ∀ X, Val X}
    (hv : ∀ X, v X = M.assignment c.1 X (c.2 (M.localOf X)) v (z X)) :
    v = M.mixingFunction c z :=
  ((M.configModel c z).solve_eq
    ((M.configModel c z).existsUnique_solution ⟨_, M.configModel_isRecursiveFor c z⟩) hv).symm

variable [∀ X, MeasurableSpace (Val X)] [∀ X, MeasurableSpace (Noise X)]

/-- **Equation (9).** The distribution of the endogenous variables: the convex combination, with
weights `p_{r,h}`, of the pushforwards of the noise distribution `ζ` along the mixing functions. -/
noncomputable def endogenousLaw (ζ : Measure (∀ X, Noise X)) : Measure (∀ X, Val X) :=
  ∑ c, M.activationLaw c • ζ.map (M.mixingFunction c)

/-- The product noise distribution `ζ` of Definition 1, from one distribution per noise
variable. -/
noncomputable def productNoise (ζ : ∀ X, Measure (Noise X)) : Measure (∀ X, Noise X) :=
  Measure.pi ζ

/-- **Equation (9) is a probability distribution** when the noise distribution is one and every
mixing function is measurable. -/
theorem endogenousLaw_isProbability (ζ : Measure (∀ X, Noise X)) [IsProbabilityMeasure ζ]
    (hM : ∀ c, Measurable (M.mixingFunction c)) : IsProbabilityMeasure (M.endogenousLaw ζ) := by
  constructor
  rw [endogenousLaw, _root_.sum_apply]
  simp only [smul_apply, Measure.map_apply (hM _) MeasurableSet.univ, Set.preimage_univ,
    measure_univ, smul_eq_mul, mul_one]
  exact PMF.sum_fintype_eq_one _

end MixtureCausalModel

/-! ## The category `CSprob` (Equation 7) -/

/-- An object of **`CSprob`**: a measurable space, standing for the convex space of probability
distributions on it. -/
structure CSprob where
  /-- The sample space. -/
  carrier : Type
  /-- Its measurable structure. -/
  [measurableSpace : MeasurableSpace carrier]

attribute [instance] CSprob.measurableSpace

/-- An object of `CSprob` is used as its underlying type. -/
instance : CoeSort CSprob Type := ⟨CSprob.carrier⟩

/-- **Equation (7).** The convex combination `cc_λ(P₁, P₂) = λ P₁ + (1 - λ) P₂` of two probability
distributions, for `λ ∈ [0, 1]`. -/
noncomputable def ProbabilityMeasure.cc {X : Type*} [MeasurableSpace X] (t : NNReal) (ht : t ≤ 1)
    (P Q : ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨(t : ENNReal) • P.toMeasure + ((1 - t : NNReal) : ENNReal) • Q.toMeasure, by
    constructor
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le ht, ENNReal.coe_one]⟩

/-- The measure underlying `cc_λ(P₁, P₂)`. -/
@[simp] theorem ProbabilityMeasure.toMeasure_cc {X : Type*} [MeasurableSpace X] (t : NNReal)
    (ht : t ≤ 1) (P Q : ProbabilityMeasure X) :
    (ProbabilityMeasure.cc t ht P Q).toMeasure =
      (t : ENNReal) • P.toMeasure + ((1 - t : NNReal) : ENNReal) • Q.toMeasure := rfl

/-- A morphism of **`CSprob`**: a map between probability distributions that commutes with every
convex combination `cc_λ`. The paper also asks these maps to be measurable; we drop that. -/
@[ext]
structure AffineProbMap (X Y : CSprob) where
  /-- The map on probability distributions. -/
  toFun : ProbabilityMeasure X → ProbabilityMeasure Y
  /-- It commutes with convex combinations. -/
  map_cc : ∀ t ht P Q, toFun (ProbabilityMeasure.cc t ht P Q) =
    ProbabilityMeasure.cc t ht (toFun P) (toFun Q)

/-- **`CSprob` is a category**: affine maps compose and the identity is affine. -/
instance : Category CSprob where
  Hom := AffineProbMap
  id _ := ⟨id, fun _ _ _ _ ↦ rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, fun t ht P Q ↦ by simp [f.map_cc, g.map_cc]⟩

/-! ## Definition 2 -/

/-- The generative data of an MCM, as Definition 2 sees it: a finite family of measurable mixing
functions from the exogenous space `U` to the endogenous space `V`, with probability weights
(Remark 3). -/
structure MixtureFamily (U V : Type) [MeasurableSpace U] [MeasurableSpace V] where
  /-- The configurations that index the mixing functions. -/
  Index : Type
  /-- There are finitely many configurations. -/
  [fintype : Fintype Index]
  /-- The probability of each configuration. -/
  weight : PMF Index
  /-- The mixing function of each configuration. -/
  mixing : Index → U → V
  /-- Every mixing function is measurable. -/
  measurable : ∀ i, Measurable (mixing i)

attribute [instance] MixtureFamily.fintype

namespace MixtureFamily

variable {U V : Type} [MeasurableSpace U] [MeasurableSpace V] (F : MixtureFamily U V)

/-- **Equation (9) as a map on distributions:** a noise distribution `ζ` goes to the convex
combination `cc_p(χ^{r,h})` of its pushforwards along the mixing functions. -/
noncomputable def pushMixture (ζ : ProbabilityMeasure U) : ProbabilityMeasure V :=
  ⟨∑ i, F.weight i • ζ.toMeasure.map (F.mixing i), by
    constructor
    rw [_root_.sum_apply]
    simp only [smul_apply, Measure.map_apply (F.measurable _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, smul_eq_mul, mul_one]
    exact PMF.sum_fintype_eq_one _⟩

/-- The pushforward mixture is affine in the noise distribution: it commutes with `cc_λ`. -/
theorem pushMixture_cc (t : NNReal) (ht : t ≤ 1) (P Q : ProbabilityMeasure U) :
    F.pushMixture (ProbabilityMeasure.cc t ht P Q) =
      ProbabilityMeasure.cc t ht (F.pushMixture P) (F.pushMixture Q) := by
  apply Subtype.ext
  change ∑ i, F.weight i • ((t : ENNReal) • P.toMeasure +
      ((1 - t : NNReal) : ENNReal) • Q.toMeasure).map (F.mixing i) =
    (t : ENNReal) • (∑ i, F.weight i • P.toMeasure.map (F.mixing i)) +
      ((1 - t : NNReal) : ENNReal) • (∑ i, F.weight i • Q.toMeasure.map (F.mixing i))
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.map_add _ _ (F.measurable i), Measure.map_smul _ (F.measurable i).aemeasurable,
    Measure.map_smul _ (F.measurable i).aemeasurable, smul_add,
    smul_comm (F.weight i) (t : ENNReal), smul_comm (F.weight i) ((1 - t : NNReal) : ENNReal)]

/-- The affine map `MCM_f : P(U) → P(V)` of Definition 2. -/
noncomputable def toHom : CSprob.mk U ⟶ CSprob.mk V :=
  ⟨F.pushMixture, F.pushMixture_cc⟩

/-- **Definition 2 (category-theoretic MCM).** The functor `Ind → CSprob` that sends the source
object to the exogenous distributions, the target object to the endogenous distributions, and the
unique arrow to the pushforward mixture. -/
noncomputable def toFunctor : ComposableArrows CSprob 1 :=
  ComposableArrows.mk₁ F.toHom

/-- An SCM is an MCM with a single configuration: its mixing function `M` has weight one. -/
noncomputable def ofSCM (f : U → V) (hf : Measurable f) : MixtureFamily U V where
  Index := Unit
  weight := PMF.pure ()
  mixing _ := f
  measurable _ := hf

/-- For an SCM, Definition 2 gives the plain pushforward of the noise distribution, as in the
paper's remark after Definition 4. -/
theorem ofSCM_apply (f : U → V) (hf : Measurable f) (ζ : ProbabilityMeasure U) :
    ((ofSCM f hf).pushMixture ζ).toMeasure = ζ.toMeasure.map f := by
  change ∑ _ : Unit, PMF.pure () _ • _ = _
  simp only [Finset.univ_unique, PUnit.default_eq_unit, PMF.pure_apply, ite_true,
    Finset.sum_singleton, one_smul]
  rfl

end MixtureFamily

/-- **An MCM in the sense of Definition 1 gives one in the sense of Definition 2**, once its mixing
functions are known to be measurable. -/
noncomputable def MixtureCausalModel.toMixtureFamily {n : ℕ} {Val Noise : Fin n → Type}
    [∀ X, Nonempty (Val X)] [∀ X, MeasurableSpace (Val X)] [∀ X, MeasurableSpace (Noise X)]
    (M : MixtureCausalModel Val Noise) (hM : ∀ c, Measurable (M.mixingFunction c)) :
    MixtureFamily (∀ X, Noise X) (∀ X, Val X) where
  Index := M.Config
  weight := M.activationLaw
  mixing := M.mixingFunction
  measurable := hM

/-- Definition 1 and Definition 2 give the same endogenous distribution (Equation 9). -/
theorem MixtureCausalModel.toMixtureFamily_pushMixture {n : ℕ} {Val Noise : Fin n → Type}
    [∀ X, Nonempty (Val X)] [∀ X, MeasurableSpace (Val X)] [∀ X, MeasurableSpace (Noise X)]
    (M : MixtureCausalModel Val Noise) (hM : ∀ c, Measurable (M.mixingFunction c))
    (ζ : ProbabilityMeasure (∀ X, Noise X)) :
    ((M.toMixtureFamily hM).pushMixture ζ).toMeasure = M.endogenousLaw ζ.toMeasure := rfl

/-! ## Definition 4 -/

/-- **Definition 4 (category of MCMs).** The functor category `Ind ⥤ CSprob`: objects are
functors from the index category with one arrow, morphisms are natural transformations,
composition and identities are componentwise. -/
abbrev MCMCategory := ComposableArrows CSprob 1

/-- **Equation (10).** A morphism `η : MCM → MCM'` of Definition 4 makes the square commute:
pushing forward and then applying the endogenous component equals applying the exogenous
component and then pushing forward. -/
theorem MCMCategory.square {F G : MCMCategory} (η : F ⟶ G) :
    F.map' 0 1 ≫ η.app 1 = η.app 0 ≫ G.map' 0 1 :=
  η.naturality _

/-! ## The discrete case in `DStoch` (bridge to Lorenz and Tull) -/

namespace MixtureFamily

open CompositionalAbstraction

variable {U V : Type} [MeasurableSpace U] [MeasurableSpace V]

/-- In the discrete case, the generative process of an MCM is a channel of Lorenz and Tull's
Markov category `DStoch`: from the noise value `u`, draw a configuration and apply its mixing
function. -/
noncomputable def channel (F : MixtureFamily U V) : DStoch.of U ⟶ DStoch.of V :=
  fun u ↦ F.weight.map fun i ↦ F.mixing i u

/-- **Equation (9) in `DStoch`.** Feeding a discrete noise distribution `ζ` into the MCM channel
gives the mixture, with weights `p`, of the pushforwards of `ζ` along the mixing functions. In
`DStoch` a convex combination with weights `p` is `p.bind`. -/
theorem bind_channel (F : MixtureFamily U V) (ζ : PMF U) :
    ζ.bind F.channel = F.weight.bind fun i ↦ ζ.map (F.mixing i) := by
  simp only [PMF.map]
  exact PMF.bind_comm ζ F.weight fun u i ↦ PMF.pure (F.mixing i u)

end MixtureFamily

end AbstractionNetworks
