import LeanInterp.ConstructiveAbstraction.WellDefined
import LeanInterp.Common.LinearSCM

/-!
# The linear case: the macro noise and Proposition 1 (Section 5)

The micro model is linear, `x = A x + n`, and the aggregation is a linear map `P`. We look for a
linear macro noise `q(x, n)` such that the macro state `x̄ = P x` and the macro noise `n̄ = q(x, n)`
satisfy a linear macro model `x̄ = Ā x̄ + n̄` (Equation 1).

**Proposition 1** says the macro noise must be `q(x, n) = (P A - Ā P) x + P n` (Equation 3). We
read Equation (1) as the structural macro equation, holding for every `(x, n)` (the linear instance
of Equation 4). Then the form of `q` is forced (`macroEquation_iff`). The paper derives it through
the kernel condition of Equation (2). We prove that Equation (2) holds exactly when
`P (A x + n) = B (P x) + C q(x, n)` for some linear maps `B`, `C`, and that `C` is then invertible
when `P` is onto (`kernelCondition_iff_exists`, `noiseCoefficient_bijective`). Equation (2)
together with Equation (1) at solutions only does not force the form of `q`
(`proposition1_needs_structural_reading`).

We work with linear maps over any field `K`. `Linear.lean` gives the overview of Section 5. The
linear model itself is the shared `LeanInterp.LinearSCM` (`LeanInterp/Common/LinearSCM.lean`), which
D'Acunto et al.'s constructive linear causal abstraction also uses: `linearSCM A` is its mechanism.
When the aggregation commutes with the models, `P A = Ā P`, the canonical macro noise is the
aggregated micro noise `P n` (`macroNoise_eq_of_commutes`).

## Main declarations

* `linearSCM`, `isSolution_linearSCM_iff`: the linear SCM `x = A x + n`, built on
  `LeanInterp.LinearSCM`.
* `canonicalNoise`, `macroNoise`: Equation (3).
* `macroNoise_eq_of_commutes`: a commuting aggregation gives the macro noise `P n`.
* `macroEquation_iff`: Proposition 1.
* `KernelCondition`, `kernelCondition_iff_exists`, `noiseCoefficient_bijective`,
  `kernelCondition_canonicalNoise`: Equation (2) and the proof of Proposition 1.
* `scaledAlternativeNoise`, `proposition1_needs_structural_reading`: Equation (2) alone does not
  force Equation (3).
-/

namespace ConstructiveAbstraction

namespace Linear

open LinearMap

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-! ## The linear model and the macro noise -/

/-- The **linear SCM** `x = A x + n`. The noise lives in the same space as the state. Its mechanism
is the mechanism of the shared linear model `LeanInterp.LinearSCM` with coefficient map `A`. -/
def linearSCM (A : V →ₗ[K] V) : SCM V V := ⟨(⟨A⟩ : LeanInterp.LinearSCM K V).mechanism⟩

/-- The mechanism of the linear SCM is `x ↦ A x + n`. -/
@[simp] theorem linearSCM_mechanism (A : V →ₗ[K] V) (x n : V) :
    (linearSCM A).mechanism x n = A x + n := rfl

/-- The solutions of `linearSCM A` are the solutions of the shared linear model with coefficient
map `A`. -/
theorem isSolution_linearSCM_iff (A : V →ₗ[K] V) (n x : V) :
    (linearSCM A).IsSolution n x ↔ (⟨A⟩ : LeanInterp.LinearSCM K V).IsSolution n x := Iff.rfl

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

/-- **A commuting aggregation needs only the aggregated noise.** If `P A = Ā P`
(`LeanInterp.LinearSCM.Commutes`), the canonical macro noise of Equation (3) is `P n`: it does not
read the micro state. -/
theorem macroNoise_eq_of_commutes
    (h : LeanInterp.LinearSCM.Commutes P (⟨A⟩ : LeanInterp.LinearSCM K V) ⟨Abar⟩) (x n : V) :
    macroNoise A P Abar x n = P n := by
  rw [macroNoise_apply, ← LinearMap.comp_apply P A, show P ∘ₗ A = Abar ∘ₗ P from h,
    LinearMap.comp_apply, sub_self, zero_add]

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

end Linear

end ConstructiveAbstraction
