import Mathlib

/-!
# Erased or misread: the oblique split of a linear record

A **linear record** is a linear map `A : V → W`. An archive reads its records through a **band**
`B ⊆ V`, a subspace of signals it knows how to name. Suppose the record is faithful on the band:
`A` restricted to `B` is a bijection onto the range of `A`. Then every record has exactly one
reading inside the band. The **reading map** is `Π = (A|_B)⁻¹ ∘ A`.

We prove that `Π` is the projection onto `B` along `ker A` (target T2a). Every signal `q` splits
uniquely as `q = b + k` with `b ∈ B` and `k ∈ ker A`. The part `k` is **erased**: the record
does not see it. The part `b = Π q` is an **impostor**: a band signal that produces the same
record as `q`. No test on the record can tell `q` from `Π q`. So a signal outside the band is
partly erased and partly misread as a band signal, and the record cannot say which.

The identities are standard (oblique projections; Unser and Aldroubi 1994, Eldar 2003). We record
them because the rest of the folder reads archives this way.

## Main declarations

* `bandRecord`: the record restricted to the band, as a map onto the range.
* `readingMap`: `Π = (A|_B)⁻¹ ∘ A`.
* `record_readingMap`: `A (Π q) = A q`, so the impostor is undetectable.
* `readingMap_idem`, `range_readingMap`, `ker_readingMap`: `Π` is idempotent, with range `B`
  and kernel `ker A`.
* `existsUnique_split`: the unique split `q = Π q + (q - Π q)` into band and erased parts.
* `readingMap_example`: on `ℝ²`, the record `x + y` with band the first axis misreads the
  second axis as the first.
-/

namespace LeanInterp.QueerSpectral

open LinearMap

variable {𝕜 V W : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]

/-- **The record restricted to the band**, as a map from `B` onto the range of `A`. The standing
hypothesis of this file is that it is a bijection. -/
def bandRecord (A : V →ₗ[𝕜] W) (B : Submodule 𝕜 V) : B →ₗ[𝕜] range A :=
  codRestrict (range A) (A.domRestrict B) fun b => mem_range_self A b

/-- **The reading map** `Π = (A|_B)⁻¹ ∘ A`: it reads each record as the unique band signal that
produces it. -/
noncomputable def readingMap (A : V →ₗ[𝕜] W) (B : Submodule 𝕜 V)
    (hbij : Function.Bijective (bandRecord A B)) : V →ₗ[𝕜] V :=
  B.subtype ∘ₗ (LinearEquiv.ofBijective (bandRecord A B) hbij).symm.toLinearMap ∘ₗ A.rangeRestrict

variable {A : V →ₗ[𝕜] W} {B : Submodule 𝕜 V} (hbij : Function.Bijective (bandRecord A B))

/-- The reading of any signal lies in the band. -/
theorem readingMap_mem (q : V) : readingMap A B hbij q ∈ B :=
  Submodule.coe_mem _

/-- **The impostor is undetectable**: the reading `Π q` produces the same record as `q`. -/
theorem record_readingMap (q : V) : A (readingMap A B hbij q) = A q := by
  have h := (LinearEquiv.ofBijective (bandRecord A B) hbij).apply_symm_apply (A.rangeRestrict q)
  exact congrArg Subtype.val h

/-- A band signal is read as itself. -/
theorem readingMap_of_mem {b : V} (hb : b ∈ B) : readingMap A B hbij b = b := by
  have h : (LinearEquiv.ofBijective (bandRecord A B) hbij).symm (A.rangeRestrict b) = ⟨b, hb⟩ :=
    (LinearEquiv.symm_apply_eq _).mpr rfl
  simp only [readingMap, coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap, h,
    Submodule.coe_subtype]

/-- **The reading map is idempotent** (target T2a): `Π ∘ Π = Π`. -/
theorem readingMap_idem : readingMap A B hbij ∘ₗ readingMap A B hbij = readingMap A B hbij :=
  LinearMap.ext fun q => readingMap_of_mem hbij (readingMap_mem hbij q)

/-- **The reading map has range the band** (target T2a). -/
theorem range_readingMap : range (readingMap A B hbij) = B := by
  refine le_antisymm ?_ fun b hb => ⟨b, readingMap_of_mem hbij hb⟩
  rintro _ ⟨q, rfl⟩
  exact readingMap_mem hbij q

/-- **The reading map has kernel the erased signals** (target T2a): `ker Π = ker A`. -/
theorem ker_readingMap : ker (readingMap A B hbij) = ker A := by
  ext q
  simp only [mem_ker]
  constructor
  · intro h
    rw [← record_readingMap hbij q, h, map_zero]
  · intro h
    have hq : A.rangeRestrict q = 0 := Subtype.ext h
    simp only [readingMap, coe_comp, Function.comp_apply, hq, map_zero]

include hbij in
/-- **The unique split** (target T2a): every signal is a band signal plus an erased signal in
exactly one way, and the band part is the reading `Π q`. -/
theorem existsUnique_split (q : V) :
    ∃! p : V × V, p.1 ∈ B ∧ p.2 ∈ ker A ∧ q = p.1 + p.2 := by
  refine ⟨(readingMap A B hbij q, q - readingMap A B hbij q),
    ⟨readingMap_mem hbij q, ?_, (add_sub_cancel _ _).symm⟩, ?_⟩
  · rw [mem_ker, map_sub, record_readingMap, sub_self]
  · rintro ⟨b, k⟩ ⟨hb, hk, hq⟩
    dsimp only at hb hk hq
    have hread : readingMap A B hbij q = b := by
      rw [hq, map_add, readingMap_of_mem hbij hb,
        show readingMap A B hbij k = 0 from (ker_readingMap hbij ▸ hk : k ∈ ker _), add_zero]
    refine Prod.ext hread.symm ?_
    dsimp only
    rw [hread, hq, add_sub_cancel_left]

/-! ### A concrete misreading -/

/-- The record `(x, y) ↦ x + y` on `ℝ²`. -/
def sumRecord : (Fin 2 → ℝ) →ₗ[ℝ] ℝ where
  toFun v := v 0 + v 1
  map_add' v w := by simp only [Pi.add_apply]; ring
  map_smul' c v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The band: the first axis of `ℝ²`. -/
def firstAxis : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {Pi.single 0 1}

/-- A vector lies on the first axis exactly when its second coordinate is zero. -/
theorem mem_firstAxis {v : Fin 2 → ℝ} : v ∈ firstAxis ↔ v 1 = 0 := by
  rw [firstAxis, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    simp
  · intro h
    refine ⟨v 0, funext fun i => ?_⟩
    fin_cases i <;> simp [h]

/-- The record `x + y` is a bijection from the first axis onto its range. -/
theorem sumRecord_bijective : Function.Bijective (bandRecord sumRecord firstAxis) := by
  constructor
  · rintro ⟨v, hv⟩ ⟨w, hw⟩ h
    have h' : v 0 + v 1 = w 0 + w 1 := congrArg Subtype.val h
    have hv1 := mem_firstAxis.mp hv
    have hw1 := mem_firstAxis.mp hw
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i
    · simpa [hv1, hw1] using h'
    · simp [hv1, hw1]
  · rintro ⟨r, q, rfl⟩
    refine ⟨⟨Pi.single 0 (q 0 + q 1), mem_firstAxis.mpr (by simp)⟩, Subtype.ext ?_⟩
    change sumRecord (Pi.single 0 (q 0 + q 1)) = sumRecord q
    simp [sumRecord]

/-- Sanity for T2a: the second axis `(0, 1)` lies outside the band and is read as the first
axis `(1, 0)`. Its erased part is `(-1, 1)`, which the record does not see. -/
theorem readingMap_example :
    readingMap sumRecord firstAxis sumRecord_bijective (Pi.single 1 1) = Pi.single 0 1 := by
  set q : Fin 2 → ℝ := Pi.single 1 1
  set P := readingMap sumRecord firstAxis sumRecord_bijective
  have hmem : P q 1 = 0 := mem_firstAxis.mp (readingMap_mem sumRecord_bijective q)
  have hrec : P q 0 + P q 1 = q 0 + q 1 := record_readingMap sumRecord_bijective q
  rw [hmem, add_zero] at hrec
  funext i
  fin_cases i
  · simpa [q] using hrec
  · simpa using hmem

end LeanInterp.QueerSpectral
