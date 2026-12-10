import LeanInterp.ConstructiveAbstraction.WellDefined

/-!
# The linear case: the unique form of the macro noise (Zhu, Garrido Mejia and Janzing, Section 5)

The micro model is linear, `x = A x + n`, and the aggregation is a linear map `P`. We look for a
linear macro noise `q(x, n)` such that the macro state `x̄ = P x` and the macro noise `n̄ = q(x, n)`
satisfy a linear macro model `x̄ = Ā x̄ + n̄` (Equation 1).

* **Proposition 1.** The macro noise must be `q(x, n) = (P A - Ā P) x + P n` (Equation 3).
  We read Equation (1) as the structural macro equation, holding for every `(x, n)` (the linear
  instance of Equation 4). Then the form of `q` is forced (`macroEquation_iff`). The paper derives
  it through the kernel condition of Equation (2). We prove that Equation (2) holds exactly when
  `P (A x + n) = B (P x) + C q(x, n)` for some linear maps `B`, `C`, and that `C` is then
  invertible when `P` is onto (`kernelCondition_iff_exists`, `noiseCoefficient_bijective`).
  Equation (2) together with Equation (1) at solutions only does not force the form of `q`
  (`proposition1_needs_structural_reading`).
* **Theorem 2.** With this `q`, every implementation of a macro intervention has the macro effect
  predicted by the macro model. As for Theorem 4, the proof needs the intervened macro equation to
  have at most one solution. For shift interventions this holds when `I - Ā` is injective, and the
  macro effect is `(I - Ā) x̄ = q(s(n), n) + c̄` (`theorem2_shift`). Without macro uniqueness
  the conclusion fails, already for a linear model (`Theorem2Counterexample`).
* **Theorem 3.** Under Assumption 4, every macro shift has an implementation that is a micro shift.
  We prove it under the literal reading (all `2 k̄` rows independent, `theorem3`) and under a
  weaker reading (the two row spaces meet only in zero, `theorem3_of_disjoint`). Assumption 3
  (`k ≥ 2 k̄`) is not needed: it follows from the literal Assumption 4
  (`assumption4_implies_assumption3`).
* **Remark 2.** Theorems 2 and 3 make the linear macro model a well-defined macro causal model
  for the class of shift interventions (`remark2`).

We work with linear maps over any field `K`. The paper uses `ℝ`, matrices, `k = dim X` and
`k̄ = dim X̄`. A matrix `P ∈ ℝ^{k̄ × k}` of full rank `k̄` is a linear map that is onto. The micro
noise lives in the micro state space and the macro noise in the macro state space, as in the
paper.

## Main declarations

* `linearSCM`: the linear SCM `x = A x + n`.
* `canonicalNoise`, `macroNoise`: Equation (3).
* `macroEquation_iff`: Proposition 1.
* `KernelCondition`, `kernelCondition_iff_exists`, `noiseCoefficient_bijective`,
  `kernelCondition_canonicalNoise`: Equation (2) and the proof of Proposition 1.
* `scaledAlternativeNoise`, `proposition1_needs_structural_reading`: Equation (2) alone does not
  force Equation (3).
* `linear_factorization`, `theorem2`, `theorem2_wellDefined`, `theorem2_shift`: Theorem 2.
* `Theorem2Counterexample.theorem2_needs_macro_uniqueness`: Theorem 2 fails without macro
  uniqueness.
* `isImplementation_shift_iff`: Equations (9) and (10).
* `theorem3`, `theorem3_of_disjoint`, `assumption4_implies_assumption3`: Theorem 3.
* `remark2`: Remark 2.
-/

namespace ConstructiveAbstraction

namespace Linear

open LinearMap

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-! ## The linear model and the macro noise -/

/-- The **linear SCM** `x = A x + n`. The noise lives in the same space as the state. -/
def linearSCM (A : V →ₗ[K] V) : SCM V V := ⟨fun x n ↦ A x + n⟩

/-- The mechanism of the linear SCM is `x ↦ A x + n`. -/
@[simp] theorem linearSCM_mechanism (A : V →ₗ[K] V) (x n : V) :
    (linearSCM A).mechanism x n = A x + n := rfl

/-- **Equation (3)**, as a linear map on pairs `(x, n)`: the canonical macro noise
`q(x, n) = (P A - Ā P) x + P n`. Here `A` is the micro causal map, `P` the aggregation map and `Ā`
the macro causal map chosen by the practitioner (Remark 1). -/
def canonicalNoise (A : V →ₗ[K] V) (P : V →ₗ[K] W) (Abar : W →ₗ[K] W) : V × V →ₗ[K] W :=
  (P ∘ₗ A - Abar ∘ₗ P) ∘ₗ fst K V V + P ∘ₗ snd K V V

/-- Equation (3) as a function of the state and the noise, the form `q : X × N → N̄` that the
general definitions use. -/
def macroNoise (A : V →ₗ[K] V) (P : V →ₗ[K] W) (Abar : W →ₗ[K] W) : V → V → W :=
  fun x n ↦ canonicalNoise A P Abar (x, n)

variable {A : V →ₗ[K] V} {P : V →ₗ[K] W} {Abar : W →ₗ[K] W}

/-- The canonical macro noise is `P (A x) - Ā (P x) + P n`. -/
@[simp] theorem macroNoise_apply (x n : V) :
    macroNoise A P Abar x n = P (A x) - Abar (P x) + P n := by
  simp [macroNoise, canonicalNoise]

/-- The canonical macro noise as a linear map on pairs agrees with `macroNoise`. -/
@[simp] theorem canonicalNoise_apply (x n : V) :
    canonicalNoise A P Abar (x, n) = P (A x) - Abar (P x) + P n :=
  macroNoise_apply x n

/-! ## Proposition 1 -/

/-- **Equation (1) as a structural equation.** The linear macro noise `q` turns the aggregated
micro mechanism into the macro model `x̄ = Ā x̄ + n̄`: for every state `x` and noise `n`,
`P (A x + n) = Ā (P x) + q(x, n)`. This is Equation (4) for the linear macro mechanism. -/
def SatisfiesMacroEquation (A : V →ₗ[K] V) (P : V →ₗ[K] W) (Abar : W →ₗ[K] W)
    (q : V × V →ₗ[K] W) : Prop :=
  ∀ x n, P (A x + n) = Abar (P x) + q (x, n)

/-- **Proposition 1 (unique form for `q`).** A linear macro noise `q` turns the micro model into
the macro model `x̄ = Ā x̄ + n̄` exactly when it is the canonical one,
`q(x, n) = (P A - Ā P) x + P n` (Equation 3). -/
theorem macroEquation_iff (q : V × V →ₗ[K] W) :
    SatisfiesMacroEquation A P Abar q ↔ q = canonicalNoise A P Abar := by
  constructor
  · intro h
    refine LinearMap.ext fun ⟨x, n⟩ ↦ ?_
    have hxn := h x n
    rw [map_add] at hxn
    have e : q (x, n) = (Abar (P x) + q (x, n)) - Abar (P x) := by abel
    rw [canonicalNoise_apply, e, ← hxn]
    abel
  · rintro rfl x n
    simp only [canonicalNoise_apply, map_add]
    abel

/-- The canonical macro noise satisfies the macro equation. -/
theorem satisfiesMacroEquation_canonicalNoise :
    SatisfiesMacroEquation A P Abar (canonicalNoise A P Abar) :=
  (macroEquation_iff _).2 rfl

/-- The **aggregated mechanism** `P (A I)`: the linear map `(x, n) ↦ P (A x + n)`. -/
def aggregatedMechanism (A : V →ₗ[K] V) (P : V →ₗ[K] W) : V × V →ₗ[K] W :=
  P ∘ₗ (A ∘ₗ fst K V V + snd K V V)

/-- The **coordinate map** `(P 0; q_x q_n)`: the linear map `(x, n) ↦ (P x, q(x, n))` into pairs
of a macro state and a macro noise. -/
def coordinateMap (P : V →ₗ[K] W) (q : V × V →ₗ[K] W) : V × V →ₗ[K] W × W :=
  (P ∘ₗ fst K V V).prod q

/-- **Equation (2) (the kernel condition).** Every `(x, n)` that the coordinate map sends to zero
is also sent to zero by the aggregated mechanism. This is what it takes for `P (A I)` to be a
function of the macro state and the macro noise. -/
def KernelCondition (A : V →ₗ[K] V) (P : V →ₗ[K] W) (q : V × V →ₗ[K] W) : Prop :=
  ker (coordinateMap P q) ≤ ker (aggregatedMechanism A P)

omit [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] in
/-- Over a field, a linear map `g` is a function of a linear map `f` when the kernel of `f` lies in
the kernel of `g`: then `g = h ∘ f` for some linear map `h`. -/
theorem exists_comp_eq_of_ker_le {E F G : Type*} [AddCommGroup E] [Module K E] [AddCommGroup F]
    [Module K F] [AddCommGroup G] [Module K G] (f : E →ₗ[K] F) (g : E →ₗ[K] G)
    (h : ker f ≤ ker g) : ∃ hmap : F →ₗ[K] G, hmap ∘ₗ f = g := by
  obtain ⟨ext, hext⟩ :=
    LinearMap.exists_extend (((ker f).liftQ g h) ∘ₗ f.quotKerEquivRange.symm.toLinearMap)
  refine ⟨ext, LinearMap.ext fun x ↦ ?_⟩
  have := LinearMap.congr_fun hext ⟨f x, LinearMap.mem_range_self f x⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    LinearEquiv.coe_toLinearMap] at this
  rw [LinearMap.comp_apply, this, LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

/-- **The kernel condition, unpacked.** Equation (2) holds exactly when the aggregated mechanism
factors linearly through the macro state and the macro noise: there are linear maps `B` and `C`
with `P (A x + n) = B (P x) + C q(x, n)`. So Equation (2) alone gives a macro model
`x̄ = B x̄ + C n̄`. The paper's form `x̄ = Ā x̄ + n̄` is the normalization `B = Ā`, `C = I`. -/
theorem kernelCondition_iff_exists (q : V × V →ₗ[K] W) :
    KernelCondition A P q ↔
      ∃ B C : W →ₗ[K] W, ∀ x n, P (A x + n) = B (P x) + C (q (x, n)) := by
  constructor
  · intro h
    obtain ⟨hmap, hcomp⟩ := exists_comp_eq_of_ker_le _ _ h
    refine ⟨hmap ∘ₗ inl K W W, hmap ∘ₗ inr K W W, fun x n ↦ ?_⟩
    have := LinearMap.congr_fun hcomp (x, n)
    simp only [aggregatedMechanism, coordinateMap, LinearMap.comp_apply, LinearMap.prod_apply,
      Function.prod, LinearMap.add_apply, fst_apply, snd_apply] at this
    rw [← this, LinearMap.comp_apply, LinearMap.comp_apply, ← map_add]
    simp
  · rintro ⟨B, C, hBC⟩ ⟨x, n⟩ hx
    simp only [coordinateMap, mem_ker, LinearMap.prod_apply, Function.prod, LinearMap.comp_apply,
      fst_apply, Prod.mk_eq_zero] at hx
    simp only [aggregatedMechanism, mem_ker, LinearMap.comp_apply, LinearMap.add_apply,
      fst_apply, snd_apply]
    rw [hBC, hx.1, hx.2, map_zero, map_zero, add_zero]

/-- **The noise coefficient is invertible** (the step "C must be invertible" in the proof of
Proposition 1). If `P` is onto, the macro space is finite-dimensional, and
`P (A x + n) = B (P x) + C q(x, n)`, then `C` is a bijection. Setting `x = 0` gives
`P n = C q(0, n)`, so `C` is onto, and an onto endomorphism of a finite-dimensional space is a
bijection. -/
theorem noiseCoefficient_bijective [FiniteDimensional K W] (hP : Function.Surjective P)
    {q : V × V →ₗ[K] W} {B C : W →ₗ[K] W} (hBC : ∀ x n, P (A x + n) = B (P x) + C (q (x, n))) :
    Function.Bijective C := by
  have hsurj : Function.Surjective C := by
    intro w
    obtain ⟨n, rfl⟩ := hP w
    refine ⟨q (0, n), ?_⟩
    have := hBC 0 n
    simp only [map_zero, zero_add] at this
    exact this.symm
  exact ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩

/-- The canonical macro noise of Equation (3) satisfies the kernel condition of Equation (2). -/
theorem kernelCondition_canonicalNoise : KernelCondition A P (canonicalNoise A P Abar) :=
  (kernelCondition_iff_exists _).2 ⟨Abar, LinearMap.id, fun x n ↦ by
    simpa using satisfiesMacroEquation_canonicalNoise x n⟩

/-- **The row-space form in the proof of Proposition 1.** The proof begins: "The kernel condition
implies that the rows of `(q_x q_n)` lie in the row space of `(P 0)` and `P (A I)`." Equation (2)
directly gives the reverse inclusion (`kernelCondition_iff_exists`). The stated one also holds, once
`C` is known to be invertible (`noiseCoefficient_bijective`): `q = B' (P 0) + C' P (A I)` with `C'`
a bijection. Hypotheses: `P` onto and the macro space finite-dimensional. -/
theorem kernelCondition_rows [FiniteDimensional K W] (hP : Function.Surjective P)
    {q : V × V →ₗ[K] W} (hq : KernelCondition A P q) :
    ∃ B' C' : W →ₗ[K] W, Function.Bijective C' ∧
      ∀ x n, q (x, n) = B' (P x) + C' (P (A x + n)) := by
  obtain ⟨B, C, hBC⟩ := (kernelCondition_iff_exists q).1 hq
  have hC := noiseCoefficient_bijective hP hBC
  let e := LinearEquiv.ofBijective C hC
  refine ⟨-((e.symm : W →ₗ[K] W) ∘ₗ B), e.symm, e.symm.bijective, fun x n ↦ ?_⟩
  rw [hBC]
  have : (e.symm : W →ₗ[K] W) (B (P x) + C (q (x, n))) =
      e.symm (B (P x)) + q (x, n) := by
    rw [LinearEquiv.coe_toLinearMap, map_add]
    congr 1
    exact e.symm_apply_apply _
  rw [this]
  simp

/-- **Equation (1) at solutions only does not pin down `q`.** If the macro equation
`P x = Ā (P x) + q'(x, n)` is asked only at solutions `x = A x + n` of the micro model, then for any
linear `R` the macro noise `q'(x, n) = q(x, n) + R((I - A) x - n)` also satisfies it, where `q` is
the canonical noise. So Proposition 1 needs Equation (1) as a structural equation, for every
`(x, n)`, which is how we read it (`SatisfiesMacroEquation`). -/
theorem macroEquation_onSolutions_not_unique (R : V →ₗ[K] W) {x n : V} (hx : x = A x + n) :
    P x = Abar (P x) + (canonicalNoise A P Abar (x, n) + R (x - A x - n)) := by
  have hzero : x - A x - n = 0 := by
    rw [sub_sub, sub_eq_zero]; exact hx
  rw [hzero, map_zero, add_zero, canonicalNoise_apply]
  conv_lhs => rw [hx]
  rw [map_add]
  abel

/-- The alternative macro noises of `macroEquation_onSolutions_not_unique` really differ from the
canonical one: for `R ≠ 0` the extra term `R((I - A) x - n)` is nonzero at some `(x, n)`. -/
theorem onSolutions_extra_term_ne_zero {R : V →ₗ[K] W} (hR : R ≠ 0) :
    ∃ x n : V, R (x - A x - n) ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v, R v ≠ 0 := by
    by_contra h
    push Not at h
    exact hR (LinearMap.ext h)
  exact ⟨0, -v, by simpa using hv⟩

/-- The alternative macro noise with `R = c P`:
`q_c(x, n) = (P A - Ā P) x + P n + c P((I - A) x - n)`. -/
def scaledAlternativeNoise (A : V →ₗ[K] V) (P : V →ₗ[K] W) (Abar : W →ₗ[K] W) (c : K) :
    V × V →ₗ[K] W :=
  canonicalNoise A P Abar + c • (P ∘ₗ (fst K V V - A ∘ₗ fst K V V - snd K V V))

/-- `q_c(x, n) = q(x, n) + c P(x - A x - n)`. -/
theorem scaledAlternativeNoise_apply (c : K) (x n : V) :
    scaledAlternativeNoise A P Abar c (x, n) =
      canonicalNoise A P Abar (x, n) + c • P (x - A x - n) := by
  simp [scaledAlternativeNoise]

/-- The alternative macro noise `q_c` satisfies the kernel condition of Equation (2) when
`c ≠ 1`. If `P x = 0` then `q_c(x, n) = (1 - c) P(A x + n)`, so `q_c(x, n) = 0` forces
`P(A x + n) = 0`. -/
theorem kernelCondition_scaledAlternativeNoise {c : K} (hc : c ≠ 1) :
    KernelCondition A P (scaledAlternativeNoise A P Abar c) := by
  rintro ⟨x, n⟩ hx
  simp only [coordinateMap, mem_ker, LinearMap.prod_apply, Function.prod, LinearMap.comp_apply,
    fst_apply, Prod.mk_eq_zero] at hx
  obtain ⟨hPx, hq⟩ := hx
  simp only [aggregatedMechanism, mem_ker, LinearMap.comp_apply, LinearMap.add_apply,
    fst_apply, snd_apply]
  have key : (1 - c) • P (A x + n) = scaledAlternativeNoise A P Abar c (x, n) := by
    rw [scaledAlternativeNoise_apply, canonicalNoise_apply]
    simp only [map_add, map_sub, hPx, map_zero]
    module
  rw [hq, smul_eq_zero] at key
  exact key.resolve_left (sub_ne_zero.2 hc.symm)

/-- **Equation (2) and Equation (1) at solutions do not pin down `q`.** Take `c ≠ 0`, `c ≠ 1` and
`P ≠ 0`. The alternative noise `q_c` satisfies the kernel condition (Equation 2) and the macro
equation `P x = Ā (P x) + q_c(x, n)` at every solution `x = A x + n`, yet it differs from the
canonical noise of Equation (3). So Proposition 1 holds only when Equation (1) is read as a
structural equation for every `(x, n)` (`macroEquation_iff`). -/
theorem proposition1_needs_structural_reading {c : K} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hP : P ≠ 0) :
    KernelCondition A P (scaledAlternativeNoise A P Abar c) ∧
      (∀ x n, x = A x + n → P x = Abar (P x) + scaledAlternativeNoise A P Abar c (x, n)) ∧
      scaledAlternativeNoise A P Abar c ≠ canonicalNoise A P Abar := by
  refine ⟨kernelCondition_scaledAlternativeNoise hc1, fun x n hx ↦ ?_, fun h ↦ ?_⟩
  · rw [scaledAlternativeNoise_apply]
    simpa using macroEquation_onSolutions_not_unique (Abar := Abar) (c • P) hx
  · obtain ⟨v, hv⟩ : ∃ v, P v ≠ 0 := by
      by_contra h'
      push Not at h'
      exact hP (LinearMap.ext h')
    have := LinearMap.congr_fun h (0, -v)
    rw [scaledAlternativeNoise_apply, add_eq_left] at this
    simp only [map_zero, zero_sub, sub_zero, neg_neg] at this
    exact hv ((smul_eq_zero.1 this).resolve_left hc0)

/-! ## Solutions of the linear model -/

omit [AddCommGroup W] [Module K W] in
/-- The linear map `I - A`, the identity minus `A`. The linear model `x = A x + n` has the unique
solution `(I - A)⁻¹ n` when it is a bijection. -/
def identityMinus (A : V →ₗ[K] V) : V →ₗ[K] V := LinearMap.id - A

omit [AddCommGroup W] [Module K W] in
/-- `(I - A) x = x - A x`. -/
@[simp] theorem identityMinus_apply (A : V →ₗ[K] V) (x : V) : identityMinus A x = x - A x := rfl

/-- A solution `x` of the shifted linear model `x = A x + n + δ` satisfies `(I - A) x = n + δ`. -/
theorem identityMinus_eq_of_isSolution {δ n x : V}
    (h : ((linearSCM A).intervene (shiftIntervention δ)).IsSolution n x) :
    identityMinus A x = n + δ := by
  change x = A x + n + δ at h
  rw [add_assoc] at h
  exact sub_eq_of_eq_add' h

/-- If `A ∘ A = 0`, then `I - A` is a bijection with inverse `I + A`. This covers every linear
model whose causal graph has a single layer of edges, such as the motivating example. -/
theorem identityMinus_bijective_of_comp_self (hA : ∀ x, A (A x) = 0) :
    Function.Bijective (identityMinus A) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun x ↦ x + A x, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp [map_sub, hA]
  · simp [hA]

/-- Assumption 1 for a linear model. If `I - A` is a bijection, then `x = A x + n + δ` has exactly
one solution for every `n` and every shift `δ`. -/
theorem uniquelySolvable_shift (hA : Function.Bijective (identityMinus A)) (δ : V) :
    ((linearSCM A).intervene (shiftIntervention δ)).UniquelySolvable := by
  intro n
  obtain ⟨x, hx⟩ := hA.2 (n + δ)
  refine ⟨x, ?_, fun y hy ↦ hA.1 ?_⟩
  · change x = A x + n + δ
    simp only [identityMinus_apply] at hx
    rw [add_assoc, ← hx]; abel
  · rw [hx]
    exact identityMinus_eq_of_isSolution hy

/-- Assumption 1 for the linear micro model without intervention. -/
theorem uniquelySolvable_linearSCM (hA : Function.Bijective (identityMinus A)) :
    (linearSCM A).UniquelySolvable := by
  simpa using uniquelySolvable_shift hA 0

/-- The solution of the shifted linear model is `(I - A)⁻¹ (n + δ)`, written here as: `(I - A)`
sends it to `n + δ`. -/
theorem solution_shift (hA : Function.Bijective (identityMinus A)) (δ n : V) :
    (identityMinus A) (((linearSCM A).intervene (shiftIntervention δ)).solution n) = n + δ := by
  exact identityMinus_eq_of_isSolution (SCM.solution_isSolution (uniquelySolvable_shift hA δ) n)

/-- The solution of the linear micro model is `(I - A)⁻¹ n`, written here as: `(I - A)` sends it
to `n`. -/
theorem solution_linearSCM (hA : Function.Bijective (identityMinus A)) (n : V) :
    (identityMinus A) ((linearSCM A).solution n) = n := by
  simpa using solution_shift hA 0 n

/-! ## Theorem 2 -/

/-- Equation (4) holds for the linear model with the canonical macro noise of Equation (3) and
the linear macro model `x̄ = Ā x̄ + n̄`. -/
theorem linear_factorization :
    MacroFactorization (linearSCM A) P (macroNoise A P Abar) (linearSCM Abar) := by
  intro x n
  simp only [linearSCM_mechanism, macroNoise_apply, map_add]
  abel

/-- **Theorem 2 (all macro interventions are well-defined).** In the linear model with the macro
noise of Equation (3), every implementation `i` of a macro intervention `ī` has the macro effect
that the macro model predicts: `P s⁽ⁱ⁾(n) = s̄⁽ⁱ̄⁾(q(s(n), n))`.

As in Theorem 4 we assume that the intervened macro equation `x̄ = ī(Ā x̄ + n̄)` has at most one
solution at the macro noise (`hU`). The paper writes `s̄⁽ⁱ̄⁾ = (I - Ā)⁻¹`, which is the solution map
only for `ī = id`. For shifts see `theorem2_shift`. Without `hU` the conclusion can fail
(`Theorem2Counterexample.theorem2_needs_macro_uniqueness`). -/
theorem theorem2 {ibar : W → W} {i : V → V}
    (hi : IsImplementation (linearSCM A) P (macroNoise A P Abar) ibar i) (n : V)
    (hU : MacroUnique (linearSCM Abar) ibar (macroNoise A P Abar ((linearSCM A).solution n) n)) :
    P (((linearSCM A).intervene i).solution n) =
      ((linearSCM Abar).intervene ibar).solution
        (macroNoise A P Abar ((linearSCM A).solution n) n) :=
  macroEffect_eq_macroSolution linear_factorization hi n hU

/-- For a macro shift `x̄ ↦ x̄ + c̄`, the intervened macro equation `x̄ = Ā x̄ + n̄ + c̄` has at
most one solution when `I - Ā` is injective. -/
theorem macroUnique_shift (hAbar : Function.Injective (identityMinus Abar)) (cbar nbar : W) :
    MacroUnique (linearSCM Abar) (shiftIntervention cbar) nbar := by
  intro x y hx hy
  exact hAbar ((identityMinus_eq_of_isSolution hx).trans (identityMinus_eq_of_isSolution hy).symm)

/-- **Theorem 2 for macro shifts.** Every implementation `i` of the macro shift `x̄ ↦ x̄ + c̄` moves
the macro state to the solution of `(I - Ā) x̄ = q(s(n), n) + c̄`. When `I - Ā` is injective this
pins down the macro effect, so all implementations agree. -/
theorem theorem2_shift {cbar : W} {i : V → V}
    (hi : IsImplementation (linearSCM A) P (macroNoise A P Abar) (shiftIntervention cbar) i)
    (n : V) :
    (identityMinus Abar) (P (((linearSCM A).intervene i).solution n)) =
      macroNoise A P Abar ((linearSCM A).solution n) n + cbar := by
  exact identityMinus_eq_of_isSolution (macroImage_isSolution linear_factorization hi n)

/-- **Theorem 2, in the language of Definition 4.** In the linear model with the macro noise of
Equation (3), a macro intervention `ī` with at least one implementation is well-defined, provided
the intervened macro equation `x̄ = ī(Ā x̄ + n̄)` has at most one solution at every macro noise
value (`hU`). -/
theorem theorem2_wellDefined {ibar : W → W}
    (hex : ∃ i, IsImplementation (linearSCM A) P (macroNoise A P Abar) ibar i)
    (hU : ∀ nbar, MacroUnique (linearSCM Abar) ibar nbar) :
    IsWellDefinedIntervention (linearSCM A) P (macroNoise A P Abar) ibar :=
  isWellDefinedIntervention_of_factorization linear_factorization hex hU

/-! ### Theorem 2 needs macro uniqueness, already in the linear case

The micro model is
`x₀ = x₁ + n₀`, `x₁ = n₁`, so `A (a, b) = (b, 0)` and `I - A` is a bijection. The aggregation is
`P x = x₀` and the macro model is `x̄ = x̄ + n̄`, so `Ā = I` and `I - Ā = 0`. The canonical macro
noise is `q(x, n) = x₁ - x₀ + n₀`; it is `0` at every micro solution, and every macro state solves
`x̄ = x̄ + 0`. For each `c`, the micro intervention `(x₀, x₁) ↦ (x₀, x₁ + c)` implements the identity
macro intervention, and its macro effect is `n₀ + n₁ + c`. So the identity macro intervention is not
well-defined, and the conclusion of Theorem 2 fails for it. -/

namespace Theorem2Counterexample

/-- The micro causal map `A (a, b) = (b, 0)`. -/
def microMap : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ := (snd ℚ ℚ ℚ).prod 0

/-- The aggregation `P x = x₀`. -/
def aggregation : ℚ × ℚ →ₗ[ℚ] ℚ := fst ℚ ℚ ℚ

/-- The macro causal map `Ā = I`. -/
def macroMap : ℚ →ₗ[ℚ] ℚ := LinearMap.id

/-- The micro intervention `(x₀, x₁) ↦ (x₀, x₁ + c)`, a shift of the second coordinate. -/
def shiftSecond (c : ℚ) : ℚ × ℚ → ℚ × ℚ := fun x ↦ (x.1, x.2 + c)

/-- Under `shiftSecond c` the micro model has the single solution `(n₀ + n₁ + c, n₁ + c)`. -/
theorem isSolution_iff (c : ℚ) (n x : ℚ × ℚ) :
    ((linearSCM microMap).intervene (shiftSecond c)).IsSolution n x ↔
      x = (n.1 + n.2 + c, n.2 + c) := by
  obtain ⟨x₀, x₁⟩ := x
  simp only [SCM.isSolution_intervene, linearSCM_mechanism, shiftSecond, microMap,
    LinearMap.prod_apply, Function.prod, snd_apply, LinearMap.zero_apply, Prod.fst_add,
    Prod.snd_add, Prod.mk.injEq]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h1⟩
    refine ⟨?_, ?_⟩ <;> linarith

/-- The unintervened micro model has the single solution `(n₀ + n₁, n₁)`. -/
theorem isSolution_iff_zero (n x : ℚ × ℚ) :
    (linearSCM microMap).IsSolution n x ↔ x = (n.1 + n.2, n.2) := by
  have h := isSolution_iff 0 n x
  have e : shiftSecond 0 = id := funext fun x ↦ by simp [shiftSecond]
  rw [e, SCM.intervene_id] at h
  simpa using h

/-- The intervened micro model is uniquely solvable, and its solution is
`(n₀ + n₁ + c, n₁ + c)`. -/
theorem solvable (c : ℚ) :
    ((linearSCM microMap).intervene (shiftSecond c)).UniquelySolvable ∧
      ∀ n, ((linearSCM microMap).intervene (shiftSecond c)).solution n =
        (n.1 + n.2 + c, n.2 + c) := by
  have hU : ((linearSCM microMap).intervene (shiftSecond c)).UniquelySolvable :=
    fun n ↦ ⟨_, (isSolution_iff c n _).2 rfl, fun x hx ↦ (isSolution_iff c n x).1 hx⟩
  exact ⟨hU, fun n ↦ (isSolution_iff c n _).1 (SCM.solution_isSolution hU n)⟩

/-- The unintervened micro model is uniquely solvable, and its solution is `(n₀ + n₁, n₁)`. -/
theorem solution_eq (n : ℚ × ℚ) : (linearSCM microMap).solution n = (n.1 + n.2, n.2) := by
  have hU : (linearSCM microMap).UniquelySolvable :=
    fun n ↦ ⟨_, (isSolution_iff_zero n _).2 rfl, fun x hx ↦ (isSolution_iff_zero n x).1 hx⟩
  exact (isSolution_iff_zero n _).1 (SCM.solution_isSolution hU n)

/-- For every `c`, `shiftSecond c` implements the identity macro intervention. -/
theorem isImplementation (c : ℚ) :
    IsImplementation (linearSCM microMap) aggregation (macroNoise microMap aggregation macroMap)
      id (shiftSecond c) where
  solvable := (solvable c).1
  macro_target _ := rfl
  noise_preservation n := by
    rw [(solvable c).2 n, solution_eq n]
    simp [aggregation, microMap, macroMap]

/-- **The failure.** `shiftSecond 0` and `shiftSecond 1` both implement the identity macro
intervention, yet their macro effects differ at the noise `0`. So the identity macro intervention
is not well-defined. -/
theorem theorem2_needs_macro_uniqueness :
    Function.Bijective (identityMinus microMap) ∧
      IsImplementation (linearSCM microMap) aggregation
        (macroNoise microMap aggregation macroMap) id (shiftSecond 0) ∧
      IsImplementation (linearSCM microMap) aggregation
        (macroNoise microMap aggregation macroMap) id (shiftSecond 1) ∧
      aggregation (((linearSCM microMap).intervene (shiftSecond 0)).solution 0) ≠
        aggregation (((linearSCM microMap).intervene (shiftSecond 1)).solution 0) ∧
      ¬ IsWellDefinedIntervention (linearSCM microMap) aggregation
        (macroNoise microMap aggregation macroMap) id := by
  have hne : aggregation (((linearSCM microMap).intervene (shiftSecond 0)).solution 0) ≠
      aggregation (((linearSCM microMap).intervene (shiftSecond 1)).solution 0) := by
    rw [(solvable 0).2, (solvable 1).2]
    simp [aggregation]
  refine ⟨identityMinus_bijective_of_comp_self fun x ↦ ?_, isImplementation 0, isImplementation 1,
    hne, fun h ↦ hne (h.effect_unique _ _ (isImplementation 0) (isImplementation 1) 0)⟩
  simp [microMap]

end Theorem2Counterexample

/-! ## Theorem 3 -/

/-- The linear map `(P A - Ā P)(I - A)⁻¹` of Equation (10). A micro shift by `δ` moves the micro
solution by `(I - A)⁻¹ δ`, and this map gives the resulting change of the macro noise. -/
noncomputable def noiseShiftMap (hA : Function.Bijective (identityMinus A)) (P : V →ₗ[K] W)
    (Abar : W →ₗ[K] W) : V →ₗ[K] W :=
  (P ∘ₗ A - Abar ∘ₗ P) ∘ₗ ((LinearEquiv.ofBijective _ hA).symm : V →ₗ[K] V)

/-- `(P A - Ā P)(I - A)⁻¹ δ`, computed. -/
theorem noiseShiftMap_apply (hA : Function.Bijective (identityMinus A)) (δ : V) :
    noiseShiftMap hA P Abar δ =
      P (A ((LinearEquiv.ofBijective _ hA).symm δ)) -
        Abar (P ((LinearEquiv.ofBijective _ hA).symm δ)) :=
  rfl

/-- Moving the state by `y` moves the canonical macro noise by `(P A - Ā P) y`. -/
theorem macroNoise_add (x y n : V) :
    macroNoise A P Abar (x + y) n = macroNoise A P Abar x n + (P (A y) - Abar (P y)) := by
  simp only [macroNoise_apply, map_add]
  abel

/-- The micro shift by `δ` moves the micro solution by `(I - A)⁻¹ δ`. -/
theorem solution_shift_eq (hA : Function.Bijective (identityMinus A)) (δ n : V) :
    ((linearSCM A).intervene (shiftIntervention δ)).solution n =
      (linearSCM A).solution n + (LinearEquiv.ofBijective _ hA).symm δ := by
  apply hA.1
  rw [solution_shift hA, map_add, solution_linearSCM hA]
  congr 1
  exact ((LinearEquiv.ofBijective _ hA).apply_symm_apply δ).symm

/-- **Equations (9) and (10).** The micro shift `x ↦ x + δ` implements the macro shift
`x̄ ↦ x̄ + c̄` exactly when `P δ = c̄` (Equation 9) and `(P A - Ā P)(I - A)⁻¹ δ = 0`
(Equation 10). -/
theorem isImplementation_shift_iff (hA : Function.Bijective (identityMinus A)) (cbar : W)
    (δ : V) :
    IsImplementation (linearSCM A) P (macroNoise A P Abar) (shiftIntervention cbar)
        (shiftIntervention δ) ↔
      P δ = cbar ∧ noiseShiftMap hA P Abar δ = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using h.macro_target 0
    · have := h.noise_preservation 0
      rw [solution_shift_eq hA, macroNoise_add] at this
      rw [noiseShiftMap_apply]
      exact add_eq_left.mp this
  · rintro ⟨h9, h10⟩
    refine ⟨uniquelySolvable_shift hA δ, fun x ↦ by simp [h9], fun n ↦ ?_⟩
    rw [solution_shift_eq hA, macroNoise_add, ← noiseShiftMap_apply, h10, add_zero]

/-- **The macro effect of a macro shift.** Every implementation `i` of the macro shift
`x̄ ↦ x̄ + c̄` changes the macro state by a `Δ` with `(I - Ā) Δ = c̄`. So with `I - Ā` injective,
all implementations change the macro state by the same amount, `(I - Ā)⁻¹ c̄`. This is the
"intervention effect" of the macro model, read off the micro model. -/
theorem theorem2_shift_effect (hA : Function.Bijective (identityMinus A)) {cbar : W} {i : V → V}
    (hi : IsImplementation (linearSCM A) P (macroNoise A P Abar) (shiftIntervention cbar) i)
    (n : V) :
    identityMinus Abar (P (((linearSCM A).intervene i).solution n) - P ((linearSCM A).solution n))
      = cbar := by
  have h0 : IsImplementation (linearSCM A) P (macroNoise A P Abar) (shiftIntervention 0)
      (shiftIntervention 0) :=
    (isImplementation_shift_iff hA 0 0).2 ⟨map_zero P, map_zero _⟩
  have e0 := theorem2_shift h0 n
  rw [shiftIntervention_zero, SCM.intervene_id] at e0
  rw [map_sub, theorem2_shift hi n, e0]
  abel

/-- **Assumption 4 (literal reading).** The `2 k̄` rows of `P` and of `(P A - Ā P)(I - A)⁻¹` are
linearly independent together. For linear maps this says that the stacked map
`δ ↦ (P δ, (P A - Ā P)(I - A)⁻¹ δ)` is onto. -/
def Assumption4 (hA : Function.Bijective (identityMinus A)) (P : V →ₗ[K] W)
    (Abar : W →ₗ[K] W) : Prop :=
  Function.Surjective (P.prod (noiseShiftMap hA P Abar))

/-- **Theorem 3 (existence of macro shift interventions).** Under the literal Assumption 4, every
macro shift `x̄ ↦ x̄ + c̄` is implemented by some micro shift `x ↦ x + δ`. Assumption 3 is not used
(and follows from Assumption 4, see `assumption4_implies_assumption3`). -/
theorem theorem3 (hA : Function.Bijective (identityMinus A)) (h4 : Assumption4 hA P Abar)
    (cbar : W) :
    ∃ δ, IsImplementation (linearSCM A) P (macroNoise A P Abar) (shiftIntervention cbar)
      (shiftIntervention δ) := by
  obtain ⟨δ, hδ⟩ := h4 (cbar, 0)
  simp only [LinearMap.prod_apply, Function.prod, Prod.mk.injEq] at hδ
  exact ⟨δ, (isImplementation_shift_iff hA cbar δ).2 hδ⟩

/-- **Assumption 4 implies Assumption 3.** If the stacked map `V → W × W` is onto, then
`2 k̄ ≤ k`, where `k` and `k̄` are the dimensions of the micro and macro spaces. -/
theorem assumption4_implies_assumption3 [FiniteDimensional K V]
    (hA : Function.Bijective (identityMinus A)) (h4 : Assumption4 hA P Abar) :
    2 * Module.finrank K W ≤ Module.finrank K V := by
  have hle := LinearMap.finrank_range_le (P.prod (noiseShiftMap hA P Abar))
  rw [LinearMap.range_eq_top.2 h4, finrank_top] at hle
  have : FiniteDimensional K (W × W) := Module.Finite.of_surjective _ h4
  have : FiniteDimensional K W := Module.Finite.of_surjective (LinearMap.fst K W W)
    Prod.fst_surjective
  rw [Module.finrank_prod] at hle
  omega

/-- **Assumption 4 (weak reading).** `P` has full row rank, and no nonzero combination of the rows
of `P` is a combination of the rows of `(P A - Ā P)(I - A)⁻¹`. For linear maps, rows are dual
vectors: the row space of `P` is the range of the dual map `Pᵀ`. -/
def Assumption4Weak (hA : Function.Bijective (identityMinus A)) (P : V →ₗ[K] W)
    (Abar : W →ₗ[K] W) : Prop :=
  Function.Surjective P ∧
    range P.dualMap ⊓ range (noiseShiftMap hA P Abar).dualMap = ⊥

omit [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] in
/-- The linear algebra behind the weak reading. If `P` is onto and the row spaces of `P` and `Q`
meet only in zero, then `P` stays onto when restricted to the kernel of `Q`. Otherwise a nonzero
functional `φ` would vanish on `P (ker Q)`. Then `φ ∘ P` vanishes on `ker Q`, so it is a combination
of rows of `Q`, and it is a combination of rows of `P`. Hence `φ ∘ P = 0` and `φ = 0`. -/
theorem map_ker_eq_top {E F G : Type*} [AddCommGroup E] [Module K E] [AddCommGroup F]
    [Module K F] [AddCommGroup G] [Module K G] {P : E →ₗ[K] F} {Q : E →ₗ[K] G}
    (hP : Function.Surjective P) (hdisj : range P.dualMap ⊓ range Q.dualMap = ⊥) :
    (ker Q).map P = ⊤ := by
  by_contra hne
  obtain ⟨φ, hφ, hmap⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
  have hψQ : P.dualMap φ ∈ range Q.dualMap := by
    rw [range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro w hw
    have : φ (P w) ∈ ((ker Q).map P).map φ :=
      Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hw)
    rw [hmap] at this
    simpa using this
  have hψ : P.dualMap φ = 0 := by
    have : P.dualMap φ ∈ range P.dualMap ⊓ range Q.dualMap := ⟨mem_range_self _ _, hψQ⟩
    rw [hdisj] at this
    simpa using this
  apply hφ
  ext w
  obtain ⟨e, rfl⟩ := hP w
  simpa using LinearMap.congr_fun hψ e

/-- **Theorem 3 under the weak reading of Assumption 4.** If `P` is onto and the row spaces of `P`
and `(P A - Ā P)(I - A)⁻¹` meet only in zero, every macro shift has a micro shift implementation.
This reading does not ask the rows of `(P A - Ā P)(I - A)⁻¹` to be independent among themselves,
so it also covers `Ā` with `P A = Ā P`, where that map is zero. -/
theorem theorem3_of_disjoint (hA : Function.Bijective (identityMinus A))
    (h4 : Assumption4Weak hA P Abar) (cbar : W) :
    ∃ δ, IsImplementation (linearSCM A) P (macroNoise A P Abar) (shiftIntervention cbar)
      (shiftIntervention δ) := by
  have hmem : cbar ∈ (ker (noiseShiftMap hA P Abar)).map P := by
    rw [map_ker_eq_top h4.1 h4.2]; trivial
  obtain ⟨δ, hδ, hPδ⟩ := hmem
  exact ⟨δ, (isImplementation_shift_iff hA cbar δ).2 ⟨hPδ, hδ⟩⟩

/-- The literal reading of Assumption 4 implies the weak one. -/
theorem assumption4Weak_of_assumption4 (hA : Function.Bijective (identityMinus A))
    (h4 : Assumption4 hA P Abar) : Assumption4Weak hA P Abar := by
  refine ⟨fun w ↦ ?_, ?_⟩
  · obtain ⟨δ, hδ⟩ := h4 (w, 0)
    exact ⟨δ, congrArg Prod.fst hδ⟩
  · rw [eq_bot_iff]
    rintro ψ ⟨⟨φ₁, rfl⟩, ⟨φ₂, hφ₂⟩⟩
    -- The functional `(a, b) ↦ φ₁ a - φ₂ b` vanishes on the range of the stacked map.
    have hzero : ∀ w : W, φ₁ w = 0 := by
      intro w
      obtain ⟨δ, hδ⟩ := h4 (w, 0)
      simp only [LinearMap.prod_apply, Function.prod, Prod.mk.injEq] at hδ
      have := LinearMap.congr_fun hφ₂ δ
      simp only [dualMap_apply] at this
      rw [← hδ.1, ← this, hδ.2, map_zero]
    simp only [Submodule.mem_bot]
    ext δ
    simp [hzero]

/-! ## Remark 2 -/

/-- **Remark 2.** Theorems 2 and 3 make the linear macro model `x̄ = Ā x̄ + n̄`, with the macro
noise of Equation (3), a well-defined macro causal model (Definition 5) for the class of macro
shift interventions. Hypotheses: `I - A` is a bijection (Assumption 1 for the micro model and its
shifts), `I - Ā` is injective (unique macro solutions under shifts, which Theorem 2 needs), and the
weak reading of Assumption 4. -/
theorem remark2 (hA : Function.Bijective (identityMinus A))
    (hAbar : Function.Injective (identityMinus Abar)) (h4 : Assumption4Weak hA P Abar) :
    IsWellDefinedMacroModel (linearSCM A) P (macroNoise A P Abar) (linearSCM Abar)
      (Set.range shiftIntervention) := by
  refine isWellDefinedMacroModel_of_factorization linear_factorization ?_ ?_
  · rintro _ ⟨cbar, rfl⟩ nbar
    exact macroUnique_shift hAbar cbar nbar
  · intro xbar xbar'
    obtain ⟨δ, hδ⟩ := theorem3_of_disjoint hA h4 (xbar' - xbar)
    exact ⟨_, ⟨xbar' - xbar, rfl⟩, ⟨_, hδ⟩, by simp⟩

end Linear

end ConstructiveAbstraction
