import LeanInterp.AppliedCategoryTheory.PrellerCollapse
import LeanInterp.AppliedCategoryTheory.FreePregroupUnits

/-!
# Both cases of Preller's collapse occur on the free pregroup

Bradley, *What is applied category theory?*, closing remarks of Section 3.2, says that the only
functors from a free pregroup into `FVect` are those mapping to **one-dimensional** spaces.
`PrellerCollapse.finrank_eq_zero_or_one` proves dimension `0` or `1` for strong monoidal
functors. Here we show that both values occur, on the free pregroup over the toy grammar
`{n, s}` of Example 3.5, viewed as a thin monoidal category.

* **Dimension one.** The constant functor at the unit object `K` is strong monoidal
  (`unitFunctor`). It sends the noun type `n` to a one-dimensional space
  (`unitFunctor_finrank`).
* **Dimension zero.** Send a class `p` of the free pregroup to `K` if `p = 1` and to the zero
  space otherwise (`zeroFunctor`). This is a strong monoidal functor, because a product of
  classes equals `1` only when both factors do (`Free.eq_one_of_mul_eq_one`). It sends the
  noun type to the zero space (`zeroFunctor_finrank_noun`). So the paper's "one-dimensional"
  should be "at most one-dimensional", as in Preller's own Fact 1.

We realize "`K` if `p = 1`, else `0`" as the space of functions from the proposition `p = 1`
to `K`: it is `K` when the proposition holds and the zero space when it fails.

Main declarations:

* `unitFunctor`, `unitFunctor_finrank`: the one-dimensional case.
* `Fiber`, `transfer`, `tensorEquiv`, `zeroFunctor`: the strong monoidal functor with zero
  spaces.
* `zeroFunctor_finrank_noun`, `zeroFunctor_finrank_sentence`: it sends `n` and `s` to `0`.
* `both_cases_occur`: the two branches of `finrank_eq_zero_or_one` on the paper's own example.
-/

noncomputable section

open CategoryTheory MonoidalCategory Module FreePregroup
open scoped TensorProduct

universe u

namespace PrellerZero

/-! ### The constant functor at the unit -/

section UnitFunctor

variable (C : Type*) [Category C] [MonoidalCategory C] (D : Type*) [Category D]
  [MonoidalCategory D]

/-- **The constant functor at the unit object.** Every object goes to `𝟙_ D` and every arrow to
the identity. -/
def unitFunctor : C ⥤ D := (Functor.const C).obj (𝟙_ D)

/-- The constant functor at the unit is strong monoidal: the comparison maps are the left
unitor `𝟙 ⊗ 𝟙 ≅ 𝟙`. -/
def unitFunctorCoreMonoidal : (unitFunctor C D).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := λ_ (𝟙_ D)
  μIso_hom_natural_left _ _ := by simp [unitFunctor]
  μIso_hom_natural_right _ _ := by simp [unitFunctor]
  associativity _ _ _ := by
    simp only [unitFunctor, Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
    monoidal_coherence
  left_unitality _ := by simp [unitFunctor]
  right_unitality _ := by simp [unitFunctor, unitors_equal]

/-- The constant functor at the unit, as a strong monoidal functor. -/
instance : (unitFunctor C D).Monoidal := (unitFunctorCoreMonoidal C D).toMonoidal

end UnitFunctor

variable (K : Type u) [Field K]

/-- The noun type `n` as an element of the free pregroup. -/
def nounClass : Free Basic := Free.mk (Word.of [noun])

/-- The sentence type `s` as an element of the free pregroup. -/
def sentenceClass : Free Basic := Free.mk (Word.of [sentence])

/-- The constant functor at `K` sends every class, the noun type included, to a
one-dimensional space. -/
theorem unitFunctor_finrank (p : Free Basic) :
    finrank K ((unitFunctor (Free Basic) (FGModuleCat.{u} K)).obj p) = 1 :=
  Module.finrank_self K

/-! ### The functor with zero spaces -/

/-- **The fiber over `p`**: functions from the proposition `p = 1` to `K`. It is `K` when
`p = 1` and the zero space otherwise. -/
abbrev Fiber (p : Free Basic) : Type u := PLift (p = 1) → K

/-- A proposition has at most one proof, so the fiber is finite-dimensional. -/
instance (p : Free Basic) : Finite (PLift (p = 1)) := Finite.of_subsingleton

omit [Field K] in
/-- The fiber over a class other than `1` is the zero space. -/
theorem fiber_subsingleton {p : Free Basic} (hp : p ≠ 1) : Subsingleton (Fiber K p) :=
  ⟨fun _ _ => funext fun h => absurd h.down hp⟩

open Classical in
/-- **The map along `p ≤ q`**: the identity of `K` when `p = q = 1`, and zero otherwise. -/
def transfer (p q : Free Basic) : Fiber K p →ₗ[K] Fiber K q where
  toFun g _ := if hp : p = 1 then g ⟨hp⟩ else 0
  map_add' g h := by
    funext _
    by_cases hp : p = 1 <;> simp [hp]
  map_smul' c g := by
    funext _
    by_cases hp : p = 1 <;> simp [hp]

open Classical in
/-- Evaluating the transfer at a proof that `q = 1`. -/
theorem transfer_apply (p q : Free Basic) (g : Fiber K p) (hq : PLift (q = 1)) :
    transfer K p q g hq = if hp : p = 1 then g ⟨hp⟩ else 0 := rfl

/-- The comparison map `Fiber p ⊗ Fiber q → Fiber (p q)`: multiply the two values. It uses that
`p q = 1` forces `p = 1` and `q = 1`. -/
def tensorHom (p q : Free Basic) : Fiber K p ⊗[K] Fiber K q →ₗ[K] Fiber K (p * q) :=
  TensorProduct.lift <| LinearMap.mk₂ K
    (fun g h hpq => g ⟨Free.eq_one_of_mul_eq_one hpq.down⟩ *
      h ⟨Free.eq_one_of_mul_eq_one' hpq.down⟩)
    (fun _ _ _ => funext fun _ => by simp only [Pi.add_apply, add_mul])
    (fun _ _ _ => funext fun _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc])
    (fun _ _ _ => funext fun _ => by simp only [Pi.add_apply, mul_add])
    (fun _ _ _ => funext fun _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm])

/-- The comparison map multiplies the values of the two factors. -/
@[simp] theorem tensorHom_tmul (p q : Free Basic) (g : Fiber K p) (h : Fiber K q)
    (hpq : PLift (p * q = 1)) :
    tensorHom K p q (g ⊗ₜ h) hpq = g ⟨Free.eq_one_of_mul_eq_one hpq.down⟩ *
      h ⟨Free.eq_one_of_mul_eq_one' hpq.down⟩ := by
  simp [tensorHom]

open Classical in
/-- The inverse comparison map: when `p = q = 1`, send `k` to `k ⊗ 1`; otherwise to `0`. -/
def tensorInv (p q : Free Basic) : Fiber K (p * q) →ₗ[K] Fiber K p ⊗[K] Fiber K q :=
  if h : p = 1 ∧ q = 1 then
    (TensorProduct.mk K (Fiber K p) (Fiber K q)).flip (fun _ => 1) ∘ₗ
      LinearMap.pi fun _ => LinearMap.proj ⟨by rw [h.1, h.2, mul_one]⟩
  else 0

omit [Field K] in
/-- A function on a true proposition is constant. -/
theorem fiber_eq_const {p : Free Basic} (hp : p = 1) (g : Fiber K p) :
    g = fun _ => g ⟨hp⟩ := funext fun _ => rfl

/-- `tensorInv` undoes `tensorHom`. -/
theorem tensorInv_tensorHom (p q : Free Basic) :
    tensorInv K p q ∘ₗ tensorHom K p q = LinearMap.id := by
  apply TensorProduct.ext'
  intro g h
  by_cases hpq : p = 1 ∧ q = 1
  · simp only [tensorInv, dite_eq_left hpq, LinearMap.comp_apply, LinearMap.id_apply]
    change (fun _ => tensorHom K p q (g ⊗ₜ h) ⟨by rw [hpq.1, hpq.2, mul_one]⟩) ⊗ₜ[K]
      (fun _ => (1 : K)) = g ⊗ₜ h
    rw [fiber_eq_const K hpq.1 g, fiber_eq_const K hpq.2 h]
    simp only [tensorHom_tmul]
    have e1 : (fun _ : PLift (p = 1) => g ⟨hpq.1⟩ * h ⟨hpq.2⟩) =
        (g ⟨hpq.1⟩ * h ⟨hpq.2⟩) • fun _ => (1 : K) := funext fun _ => by simp
    have e2 : (fun _ : PLift (p = 1) => g ⟨hpq.1⟩) = g ⟨hpq.1⟩ • fun _ => (1 : K) :=
      funext fun _ => by simp
    have e3 : (fun _ : PLift (q = 1) => h ⟨hpq.2⟩) = h ⟨hpq.2⟩ • fun _ => (1 : K) :=
      funext fun _ => by simp
    rw [e1, e2, e3, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
      ← TensorProduct.smul_tmul', smul_smul, mul_comm]
  · simp only [tensorInv, dite_eq_right hpq, LinearMap.zero_comp, LinearMap.zero_apply,
      LinearMap.id_apply]
    rcases not_and_or.1 hpq with hp | hq
    · have := fiber_subsingleton K hp
      rw [Subsingleton.elim g 0, TensorProduct.zero_tmul]
    · have := fiber_subsingleton K hq
      rw [Subsingleton.elim h 0, TensorProduct.tmul_zero]

/-- `tensorHom` undoes `tensorInv`. -/
theorem tensorHom_tensorInv (p q : Free Basic) :
    tensorHom K p q ∘ₗ tensorInv K p q = LinearMap.id := by
  refine LinearMap.ext fun k => funext fun hpq => ?_
  have hp := Free.eq_one_of_mul_eq_one hpq.down
  have hq := Free.eq_one_of_mul_eq_one' hpq.down
  simp only [tensorInv, dite_eq_left (And.intro hp hq), LinearMap.comp_apply, LinearMap.id_apply]
  change tensorHom K p q ((fun _ => k _) ⊗ₜ (fun _ => (1 : K))) hpq = k hpq
  rw [tensorHom_tmul, mul_one]

/-- **The comparison isomorphism** `Fiber p ⊗ Fiber q ≃ Fiber (p q)`. -/
def tensorEquiv (p q : Free Basic) : Fiber K p ⊗[K] Fiber K q ≃ₗ[K] Fiber K (p * q) :=
  LinearEquiv.ofLinearMap (tensorHom K p q) (tensorInv K p q) (tensorHom_tensorInv K p q)
    (tensorInv_tensorHom K p q)

/-- The unit comparison `K ≃ Fiber 1`: a scalar is the constant function. -/
def unitEquiv : K ≃ₗ[K] Fiber K 1 where
  toFun k _ := k
  invFun g := g ⟨rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := funext fun _ => rfl

/-- The fiber as an object of `FGModuleCat`. -/
abbrev fiberObj (p : Free Basic) : FGModuleCat.{u} K := FGModuleCat.of K (Fiber K p)

/-- **The functor with zero spaces** on objects and arrows: `p ↦ Fiber p`, and an arrow
`p ≤ q` goes to `transfer p q`. -/
def zeroFunctor : Free Basic ⥤ FGModuleCat.{u} K where
  obj p := fiberObj K p
  map {p q} _ := FGModuleCat.ofHom (transfer K p q)
  map_id p := by
    apply FGModuleCat.hom_ext
    refine LinearMap.ext fun g => funext fun hp => ?_
    change transfer K p p g hp = g hp
    simp [transfer_apply, hp.down]
  map_comp {p q r} f g := by
    apply FGModuleCat.hom_ext
    refine LinearMap.ext fun x => funext fun hr => ?_
    change transfer K p r x hr = transfer K q r (transfer K p q x) hr
    by_cases hp : p = 1
    · have hq : q = 1 := le_antisymm (hr.down ▸ leOfHom g) (hp ▸ leOfHom f)
      simp [transfer_apply, hp, hq]
    · simp [transfer_apply, hp]

/-- The functor with zero spaces sends `p` to its fiber. -/
@[simp] theorem zeroFunctor_obj (p : Free Basic) : (zeroFunctor K).obj p = fiberObj K p := rfl

/-- The functor with zero spaces sends an arrow `p ≤ q` to the transfer map. -/
theorem zeroFunctor_map_hom {p q : Free Basic} (f : p ⟶ q) :
    ((zeroFunctor K).map f).hom.hom = transfer K p q := rfl

/-! ### The coherence equations, on fibers -/

/-- Naturality of the comparison in the left factor, evaluated at a proof of `q r = 1`. -/
theorem natural_left_eval (p q r : Free Basic) (g : Fiber K p) (h : Fiber K r)
    (hqr : q * r = 1) :
    tensorHom K q r (transfer K p q g ⊗ₜ h) ⟨hqr⟩ =
      transfer K (p * r) (q * r) (tensorHom K p r (g ⊗ₜ h)) ⟨hqr⟩ := by
  have hr := Free.eq_one_of_mul_eq_one' hqr
  by_cases hp : p = 1
  · simp [transfer_apply, hp, hr]
  · have hpr : p * r ≠ 1 := fun h' => hp (Free.eq_one_of_mul_eq_one h')
    simp [transfer_apply, hp, hpr]

/-- Naturality of the comparison in the right factor, evaluated at a proof of `r q = 1`. -/
theorem natural_right_eval (p q r : Free Basic) (h : Fiber K r) (g : Fiber K p)
    (hrq : r * q = 1) :
    tensorHom K r q (h ⊗ₜ transfer K p q g) ⟨hrq⟩ =
      transfer K (r * p) (r * q) (tensorHom K r p (h ⊗ₜ g)) ⟨hrq⟩ := by
  have hr := Free.eq_one_of_mul_eq_one hrq
  by_cases hp : p = 1
  · simp [transfer_apply, hp, hr]
  · have hrp : r * p ≠ 1 := fun h' => hp (Free.eq_one_of_mul_eq_one' h')
    simp [transfer_apply, hp, hrp]

/-- Associativity of the comparison, evaluated at a proof of `p (q r) = 1`. -/
theorem assoc_eval (p q r : Free Basic) (g : Fiber K p) (h : Fiber K q) (k : Fiber K r)
    (hpqr : p * (q * r) = 1) :
    transfer K (p * q * r) (p * (q * r))
        (tensorHom K (p * q) r (tensorHom K p q (g ⊗ₜ h) ⊗ₜ k)) ⟨hpqr⟩ =
      tensorHom K p (q * r) (g ⊗ₜ tensorHom K q r (h ⊗ₜ k)) ⟨hpqr⟩ := by
  have hp := Free.eq_one_of_mul_eq_one hpqr
  have hqr := Free.eq_one_of_mul_eq_one' hpqr
  have hq := Free.eq_one_of_mul_eq_one hqr
  have hr := Free.eq_one_of_mul_eq_one' hqr
  have hpq_r : p * q * r = 1 := by rw [hp, hq, hr, mul_one, mul_one]
  simp [transfer_apply, hpq_r, mul_assoc]

/-- Left unitality, evaluated at a proof of `p = 1`. -/
theorem left_unit_eval (p : Free Basic) (c : K) (g : Fiber K p) (hp : p = 1) :
    c • g ⟨hp⟩ = transfer K (1 * p) p (tensorHom K 1 p (unitEquiv K c ⊗ₜ g)) ⟨hp⟩ := by
  have h1p : (1 : Free Basic) * p = 1 := by rw [one_mul]; exact hp
  simp [transfer_apply, h1p, unitEquiv]

/-- Right unitality, evaluated at a proof of `p = 1`. -/
theorem right_unit_eval (p : Free Basic) (c : K) (g : Fiber K p) (hp : p = 1) :
    c • g ⟨hp⟩ = transfer K (p * 1) p (tensorHom K p 1 (g ⊗ₜ unitEquiv K c)) ⟨hp⟩ := by
  have hp1 : p * (1 : Free Basic) = 1 := by rw [mul_one]; exact hp
  simp [transfer_apply, hp1, unitEquiv, mul_comm]

/-- **The functor with zero spaces is strong monoidal.** The comparison maps are
`tensorEquiv`, and the unit comparison is `K ≃ Fiber 1`. Every coherence equation reduces to
associativity and unitality of multiplication in `K`, on the single fiber where all classes
equal `1`. -/
def zeroFunctorCoreMonoidal : (zeroFunctor K).CoreMonoidal where
  εIso := (unitEquiv K).toFGModuleCatIso
  μIso p q := (tensorEquiv K p q).toFGModuleCatIso
  μIso_hom_natural_left {p q} _ r := by
    apply FGModuleCat.hom_ext
    exact TensorProduct.ext' fun g h => funext fun ⟨hqr⟩ => natural_left_eval K p q r g h hqr
  μIso_hom_natural_right {p q} r _ := by
    apply FGModuleCat.hom_ext
    exact TensorProduct.ext' fun h g => funext fun ⟨hrq⟩ => natural_right_eval K p q r h g hrq
  associativity p q r := by
    apply FGModuleCat.hom_ext
    exact TensorProduct.ext_threefold fun g h k => funext fun ⟨hpqr⟩ =>
      assoc_eval K p q r g h k hpqr
  left_unitality p := by
    apply FGModuleCat.hom_ext
    exact TensorProduct.ext' fun c g => funext fun ⟨hp⟩ => left_unit_eval K p c g hp
  right_unitality p := by
    apply FGModuleCat.hom_ext
    exact TensorProduct.ext' fun g c => funext fun ⟨hp⟩ => right_unit_eval K p c g hp

/-- The functor with zero spaces, as a strong monoidal functor. -/
instance : (zeroFunctor K).Monoidal := (zeroFunctorCoreMonoidal K).toMonoidal

/-- The noun type is not the unit of the free pregroup. -/
theorem nounClass_ne_one : nounClass ≠ 1 := fun h => by
  have hnil := Word.eq_nil_of_equiv_one (Free.mk_eq_mk.1 h).1 (Free.mk_eq_mk.1 h).2
  exact List.cons_ne_nil _ _ hnil

/-- The sentence type is not the unit of the free pregroup. -/
theorem sentenceClass_ne_one : sentenceClass ≠ 1 := fun h => by
  have hnil := Word.eq_nil_of_equiv_one (Free.mk_eq_mk.1 h).1 (Free.mk_eq_mk.1 h).2
  exact List.cons_ne_nil _ _ hnil

/-- A fiber over a class other than `1` has dimension zero. -/
theorem finrank_fiber_of_ne {p : Free Basic} (hp : p ≠ 1) : finrank K (Fiber K p) = 0 := by
  have := fiber_subsingleton K hp
  exact Module.finrank_zero_of_subsingleton

/-- **The functor with zero spaces sends the noun type to the zero space.** It is a strong
monoidal functor from the free pregroup on `{n, s}` into finite-dimensional vector spaces, so
"only functors mapping to one-dimensional spaces" fails as stated. -/
theorem zeroFunctor_finrank_noun : finrank K ((zeroFunctor K).obj nounClass) = 0 :=
  finrank_fiber_of_ne K nounClass_ne_one

/-- The functor with zero spaces sends the sentence type to the zero space. -/
theorem zeroFunctor_finrank_sentence : finrank K ((zeroFunctor K).obj sentenceClass) = 0 :=
  finrank_fiber_of_ne K sentenceClass_ne_one

/-- **Both cases of Preller's collapse occur on the paper's own example.** On the free pregroup
over `{n, s}`, one strong monoidal functor into finite-dimensional spaces sends `n` to
dimension `1` and another sends it to dimension `0`. The noun type has the right dual `nʳ`, so
`PrellerCollapse.finrank_eq_zero_or_one` applies to both. -/
theorem both_cases_occur :
    finrank K ((unitFunctor (Free Basic) (FGModuleCat.{u} K)).obj nounClass) = 1 ∧
      finrank K ((zeroFunctor K).obj nounClass) = 0 :=
  ⟨unitFunctor_finrank K nounClass, zeroFunctor_finrank_noun K⟩

/-- The same over the real numbers, the paper's `FVect`. -/
theorem both_cases_occur_real :
    finrank ℝ ((unitFunctor (Free Basic) (FGModuleCat.{0} ℝ)).obj nounClass) = 1 ∧
      finrank ℝ ((zeroFunctor ℝ).obj nounClass) = 0 :=
  both_cases_occur ℝ

end PrellerZero
