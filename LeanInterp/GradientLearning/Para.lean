import LeanInterp.GradientLearning.Euclid

/-!
# Parametrised functions (Fong, Spivak and Tuyéras, Definition III.1)

A **parametrised function** from `A` to `B` is a space of parameters `P` and a smooth function
`P × A → B`. Each parameter `p` gives an ordinary function `a ↦ I(p, a)`. These are the
morphisms of the category `Para`: the model of a neural network, before any learning.

This file defines parametrised functions on Euclidean spaces with the operations of the paper:
composition in series (`ParaMap.comp`), in parallel (`ParaMap.tensor`), the identity and the
swap. It also defines the **reparametrisation** relation: two parametrised functions are the
same morphism of `Para` when a linear isometry of parameter spaces matches them.

* `ParaMap`: a parametrised function. `ParaMap.eval`: the function a parameter picks out.
* `ParaMap.comp`, `ParaMap.id`, `ParaMap.tensor`, `ParaMap.swap`.
* `ParaMap.Equiv`: equivalence by a linear isometry of parameter spaces.

Fong et al. use any differentiable bijection of parameter spaces. We use a linear isometry
because the paper's relation does not give a well defined functor to learners: see
`GradientDescent.lean`, `GradientDescentCounterexample.lean`.
-/

open scoped ContDiff

namespace LeanInterp.GradientLearning

open WithLp

section Smoothness

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The first projection of `WithLp 2 (V × W)` is smooth. -/
theorem contDiff_fst' : ContDiff ℝ ∞ (fun x : WithLp 2 (V × W) ↦ x.fst) :=
  (WithLp.fstL 2 ℝ V W).contDiff

/-- The second projection of `WithLp 2 (V × W)` is smooth. -/
theorem contDiff_snd' : ContDiff ℝ ∞ (fun x : WithLp 2 (V × W) ↦ x.snd) :=
  (WithLp.sndL 2 ℝ V W).contDiff

/-- Pairing into `WithLp 2 (V × W)` is smooth. -/
theorem contDiff_toLp' : ContDiff ℝ ∞ (fun x : V × W ↦ (toLp 2 x : WithLp 2 (V × W))) :=
  (prodContinuousLinearEquiv 2 ℝ V W).symm.contDiff

/-- A pair of smooth maps gives a smooth map into `WithLp 2 (V × W)`. -/
theorem contDiff_toLp_pair {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → V}
    {g : X → W} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x ↦ (toLp 2 (f x, g x) : WithLp 2 (V × W))) :=
  contDiff_toLp'.comp (hf.prodMk hg)

end Smoothness

/-- **Parametrised function** from `A` to `B` (Definition III.1): a Euclidean space `Param` of
parameters and a smooth function on pairs `(parameter, input)`. -/
structure ParaMap (A B : Euclid) where
  /-- The space of parameters `P`. -/
  Param : Euclid
  /-- The smooth function `I : P × A → B`. -/
  map : Euclid.Smooth (Param.prod A) B

namespace ParaMap

variable {A B C D : Euclid}

/-- The function `a ↦ I(p, a)` that a parameter `p` picks out. -/
def eval (I : ParaMap A B) (p : I.Param) (a : A) : B := I.map.toFun (toLp 2 (p, a))

/-- Evaluation is smooth in the parameter and the input together. -/
theorem eval_smooth (I : ParaMap A B) : ContDiff ℝ ∞ (fun x : I.Param × A ↦ I.eval x.1 x.2) :=
  I.map.smooth.comp contDiff_toLp'

/-- **Identity** parametrised function: no parameters, the identity map. -/
noncomputable abbrev id (A : Euclid) : ParaMap A A where
  Param := Euclid.unit
  map := ⟨fun x ↦ x.snd, contDiff_snd'⟩

/-- **Composite** parametrised function (Definition III.1): `(I ∗ J)(p, q, a) = J(q, I(p, a))`.
The parameters are the pair of parameters. -/
noncomputable abbrev comp (I : ParaMap A B) (J : ParaMap B C) : ParaMap A C where
  Param := I.Param.prod J.Param
  map := ⟨fun x ↦ J.eval x.fst.snd (I.eval x.fst.fst x.snd), by
    refine J.eval_smooth.comp ((contDiff_snd'.comp contDiff_fst').prodMk ?_)
    exact I.eval_smooth.comp ((contDiff_fst'.comp contDiff_fst').prodMk contDiff_snd')⟩

/-- **Parallel composite** (Definition III.1): the two parametrised functions run side by
side, `(I ∥ J)(p, q, a, c) = (I(p, a), J(q, c))`. -/
noncomputable abbrev tensor (I : ParaMap A B) (J : ParaMap C D) :
    ParaMap (A.prod C) (B.prod D) where
  Param := I.Param.prod J.Param
  map := ⟨fun x ↦ toLp 2 (I.eval x.fst.fst x.snd.fst, J.eval x.fst.snd x.snd.snd), by
    refine contDiff_toLp_pair ?_ ?_
    · exact I.eval_smooth.comp ((contDiff_fst'.comp contDiff_fst').prodMk
        (contDiff_fst'.comp contDiff_snd'))
    · exact J.eval_smooth.comp ((contDiff_snd'.comp contDiff_fst').prodMk
        (contDiff_snd'.comp contDiff_snd'))⟩

/-- **Braiding** of `Para` (Definition III.1): the swap `(a, b) ↦ (b, a)` with no parameters. -/
noncomputable abbrev swap (A B : Euclid) : ParaMap (A.prod B) (B.prod A) where
  Param := Euclid.unit
  map := ⟨fun x ↦ toLp 2 (x.snd.snd, x.snd.fst), contDiff_toLp_pair
    (contDiff_snd'.comp contDiff_snd') (contDiff_fst'.comp contDiff_snd')⟩

/-- **Equivalence by reparametrisation.** Two parametrised functions are equivalent when a
linear isometry of parameter spaces matches them: renaming the parameters by a rotation or a
reflection does not change the morphism. -/
def Equiv (I J : ParaMap A B) : Prop :=
  ∃ φ : I.Param ≃ₗᵢ[ℝ] J.Param, ∀ p a, J.eval (φ p) a = I.eval p a

/-- Every parametrised map is equivalent to itself. -/
theorem Equiv.refl (I : ParaMap A B) : I.Equiv I :=
  ⟨LinearIsometryEquiv.refl ℝ _, fun _ _ ↦ rfl⟩

/-- Equivalence of parametrised maps is symmetric. -/
theorem Equiv.symm {I J : ParaMap A B} (h : I.Equiv J) : J.Equiv I := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.symm, fun p a ↦ by simpa using (hφ (φ.symm p) a).symm⟩

/-- Equivalence of parametrised maps is transitive. -/
theorem Equiv.trans {I J K : ParaMap A B} (h₁ : I.Equiv J) (h₂ : J.Equiv K) : I.Equiv K := by
  obtain ⟨φ, hφ⟩ := h₁
  obtain ⟨ψ, hψ⟩ := h₂
  exact ⟨φ.trans ψ, fun p a ↦ by simp [hφ, hψ]⟩

/-- Equivalence of parametrised functions is an equivalence relation. -/
instance setoid (A B : Euclid) : Setoid (ParaMap A B) where
  r := Equiv
  iseqv := ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

/-- Series composition respects equivalence. -/
theorem comp_congr {I I' : ParaMap A B} {J J' : ParaMap B C} (hI : I.Equiv I')
    (hJ : J.Equiv J') : (I.comp J).Equiv (I'.comp J') := by
  obtain ⟨φ, hφ⟩ := hI
  obtain ⟨ψ, hψ⟩ := hJ
  refine ⟨LinearIsometryEquiv.withLpProdCongr 2 φ ψ, fun v a ↦ ?_⟩
  change J'.eval (ψ v.snd) (I'.eval (φ v.fst) a) = J.eval v.snd (I.eval v.fst a)
  rw [hφ, hψ]

/-- Parallel composition respects equivalence. -/
theorem tensor_congr {I I' : ParaMap A B} {J J' : ParaMap C D} (hI : I.Equiv I')
    (hJ : J.Equiv J') : (I.tensor J).Equiv (I'.tensor J') := by
  obtain ⟨φ, hφ⟩ := hI
  obtain ⟨ψ, hψ⟩ := hJ
  refine ⟨LinearIsometryEquiv.withLpProdCongr 2 φ ψ, fun v a ↦ ?_⟩
  change toLp 2 (I'.eval (φ v.fst) a.fst, J'.eval (ψ v.snd) a.snd) =
    toLp 2 (I.eval v.fst a.fst, J.eval v.snd a.snd)
  rw [hφ, hψ]

/-- The identity is a left unit up to reparametrisation. -/
theorem id_comp_equiv (I : ParaMap A B) : ((ParaMap.id A).comp I).Equiv I :=
  ⟨LinearIsometryEquiv.withLpUniqueProd 2 ℝ _ _, fun _ _ ↦ rfl⟩

/-- The identity is a right unit up to reparametrisation. -/
theorem comp_id_equiv (I : ParaMap A B) : (I.comp (ParaMap.id B)).Equiv I :=
  ⟨LinearIsometryEquiv.withLpProdUnique 2 ℝ _ _, fun _ _ ↦ rfl⟩

/-- Composition is associative up to reparametrisation. -/
theorem comp_assoc_equiv (I : ParaMap A B) (J : ParaMap B C) (K : ParaMap C D) :
    ((I.comp J).comp K).Equiv (I.comp (J.comp K)) :=
  ⟨LinearIsometryEquiv.withLpProdAssoc 2 ℝ _ _ _, fun _ _ ↦ rfl⟩

end ParaMap

end LeanInterp.GradientLearning
