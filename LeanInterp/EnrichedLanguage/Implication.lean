import LeanInterp.EnrichedLanguage.Limits
import LeanInterp.EnrichedLanguage.SyntaxCategory

/-!
# Enriched implication (Section 4.4)

For copresheaves `f, g` the **implication** `[f, g]` assigns to an object `c` the hom
`Ĉ(h^c × f, g)` (Definition 12). In words: inside the context `c`, how well does `f` entail `g`?
Lemma 5 says `[f, g]` is again a copresheaf. For two representables it has the explicit formula
of Theorem 4,
`[h^x, h^y](c) = inf_d min {π(d | y) / min {π(d | c), π(d | x)}, 1}`,
and `x ⇒ y` is its name (Definition 13).

We also prove the unenriched reading of Section 1.3.3 and the remark after Theorem 4: a context
`c` that is compatible with `x` but excludes `y` gives implication value `0`.

The paper then says `[f, -]` is right adjoint to `- × f`, "making `L̂` enriched Cartesian
closed". We prove the half that holds (`funHom_product_le_funHom_implication`) and the Yoneda
case. The full adjunction is false: see the last section of this file.

Main declarations: `implication` (Definition 12 and Lemma 5), `implication_representable`
(Theorem 4), `implication_mul_le`, `thin_implication_eq_one_iff` (Section 1.3.3),
`implication_representable_eq_zero`, `funHom_representable_implication` (the Yoneda case of
the adjunction).
-/

noncomputable section

open scoped unitInterval
open TextMagnitude (VCategory LanguageModel Text)

namespace EnrichedLanguage

variable {Obj : Type*} {C : VCategory I Obj}

/-- The product of values obeys `a · min {u, v} ≤ min {a u, v}` for `a ≤ 1`. -/
theorem mul_min_le (a u v : I) : a * min u v ≤ min (a * u) v :=
  le_min (mul_le_mul_right (min_le_left _ _) _)
    ((unitInterval.mul_le_right).trans (min_le_right _ _))

/-- `min 1 a = a` in `[0, 1]`. -/
@[simp] theorem one_min (a : I) : min 1 a = a := min_eq_right (unitInterval.le_one a)

/-- **Definition 12 and Lemma 5.** The implication `[f, g]`, with
`[f, g](c) = Ĉ(h^c × f, g)`. Lemma 5 says it is a copresheaf. We prove this directly:
composing `c → d` with `d → e` gives a path `c → e`, and `C(c, d) ≤ 1`. -/
def implication (f g : Copresheaf C) : Copresheaf C :=
  Copresheaf.ofMulLe (fun c => funHom (product (representable C c) f) g) fun c d => by
    refine le_funHom_iff.2 fun e => ?_
    rw [product_apply, representable_apply, mul_assoc]
    set a := C.hom c d
    calc a * (funHom (product (representable C c) f) g * min (C.hom d e) (f e))
        ≤ funHom (product (representable C c) f) g * (a * min (C.hom d e) (f e)) := by
          rw [mul_left_comm]
      _ ≤ funHom (product (representable C c) f) g * min (C.hom c e) (f e) := by
          refine mul_le_mul_right ((mul_min_le _ _ _).trans (min_le_min ?_ le_rfl)) _
          rw [mul_comm]
          exact C.hom_mul_hom_le c d e
      _ ≤ g e := by
          simpa using funHom_mul_le (product (representable C c) f) g e

/-- The value of `[f, g]` at `c`, written out:
`inf_d [min {C(c, d), f d}, g d]`. -/
theorem implication_apply (f g : Copresheaf C) (c : Obj) :
    implication f g c = ⨅ d, ihom (min (C.hom c d) (f d)) (g d) := by
  change funHom _ _ = _
  simp [funHom]

/-- **Theorem 4.** `[h^x, h^y](c) = inf_d [min {π(d | c), π(d | x)}, π(d | y)]`, where
`C(x, d)` plays the role of `π(d | x)`. -/
theorem implication_representable (x y c : Obj) :
    implication (representable C x) (representable C y) c =
      ⨅ d, ihom (min (C.hom c d) (C.hom x d)) (C.hom y d) :=
  implication_apply _ _ c

/-- **Definition 13.** The implication `x ⇒ y` is the copresheaf `[h^x, h^y]`. -/
def implies (x y : Obj) : Copresheaf C := implication (representable C x) (representable C y)

/-- **Modus ponens**, with the product of values: `[f, g](c) · f(c) ≤ g(c)`. Take `d = c` in
the formula for `[f, g](c)`. -/
theorem implication_mul_le (f g : Copresheaf C) (c : Obj) : implication f g c * f c ≤ g c := by
  have h := (iInf_le (fun d => ihom (min (C.hom c d) (f d)) (g d)) c).trans'
    (implication_apply f g c).le
  have h1 : implication f g c ≤ ihom (f c) (g c) := by
    simpa [VCategory_hom_self, one_min] using h
  exact mul_le_iff_le_ihom.2 h1

/-- **The remark after Theorem 4.** If `c` extends `x` (`C(x, c) ≠ 0`) but not `y`
(`C(y, c) = 0`), then `[h^x, h^y](c) = 0`: in the context `c`, `x` does not imply `y`. -/
theorem implication_representable_eq_zero {x y c : Obj} (hx : C.hom x c ≠ 0)
    (hy : C.hom y c = 0) : implies (C := C) x y c = 0 := by
  refine le_antisymm ?_ bot_le
  have h := (iInf_le (fun d => ihom (min (C.hom c d) (C.hom x d)) (C.hom y d)) c).trans'
    (implication_representable x y c).le
  rw [VCategory_hom_self, hy, one_min] at h
  refine h.trans ?_
  have hpos : 0 < (C.hom x c : ℝ) :=
    lt_of_le_of_ne (unitInterval.nonneg _) (fun h0 => hx (Subtype.ext h0.symm))
  have : ihom (C.hom x c) 0 = 0 := by
    apply Subtype.ext
    change LeanInterp.internalHom _ _ = _
    simp [LeanInterp.internalHom, hpos]
  exact this.le

/-! ### The unenriched reading (Section 1.3.3) -/

/-- **Section 1.3.3.** In the thin category of a preorder, `[h^x, h^y](c) = 1` exactly when
every `d` above both `c` and `x` is above `y`. The value is `0` otherwise. This is the
unenriched statement: "red implies blue in the context `c`". -/
theorem thin_implication_eq_one_iff {α : Type*} [Preorder α] (x y c : α) :
    implies (C := thinCategory α) x y c = 1 ↔ ∀ d, c ≤ d → x ≤ d → y ≤ d := by
  classical
  have key : ∀ d, ihom (min ((thinCategory α).hom c d) ((thinCategory α).hom x d))
      ((thinCategory α).hom y d) = 1 ↔ (c ≤ d → x ≤ d → y ≤ d) := fun d => by
    rw [ihom_eq_one_iff]
    simp only [thinCategory]
    by_cases hc : c ≤ d <;> by_cases hx : x ≤ d <;> by_cases hy : y ≤ d <;> simp [hc, hx, hy]
  rw [implies, implication_representable]
  change (⨅ d, _) = (⊤ : I) ↔ _
  rw [iInf_eq_top]
  exact forall_congr' fun d => key d

/-- **Example (Section 1.3.3).** Order the numbers by `≤`, read `x ≤ d` as "`d` contains `x`".
Everything that contains `2` contains `1`, so `2 ⇒ 1` holds in every context. -/
example (c : ℕ) : implies (C := thinCategory ℕ) 2 1 c = 1 :=
  (thin_implication_eq_one_iff 2 1 c).2 fun _ _ h => (by norm_num : 1 ≤ 2).trans h

/-- **Example (Section 1.3.3), a failure.** `1 ⇒ 2` fails in the context `0`: the text `1`
contains `1` but not `2`. -/
example : implies (C := thinCategory ℕ) 1 2 0 ≠ 1 := fun h =>
  absurd ((thin_implication_eq_one_iff 1 2 0).1 h 1 (by norm_num) le_rfl) (by norm_num)

/-! ### Cartesian closure (Section 4.4) -/


/-- **The half of the adjunction that holds.** `Ĉ(h × f, g) ≤ Ĉ(h, [f, g])` for every
copresheaf `h`. -/
theorem funHom_product_le_funHom_implication (h f g : Copresheaf C) :
    funHom (product h f) g ≤ funHom h (implication f g) := by
  refine le_funHom_iff.2 fun c => ?_
  refine le_funHom_iff.2 fun e => ?_
  rw [product_apply, representable_apply, mul_assoc]
  have hc : h c * min (C.hom c e) (f e) ≤ min (h e) (f e) :=
    (mul_min_le _ _ _).trans (min_le_min (by rw [mul_comm]; exact h.mul_le c e) le_rfl)
  exact (mul_le_mul_right hc _).trans (by simpa using funHom_mul_le (product h f) g e)

/-- **The adjunction on representables** (the case the paper proves). This is the enriched
Yoneda lemma applied to `[f, g]`. -/
theorem funHom_representable_implication (c : Obj) (f g : Copresheaf C) :
    funHom (representable C c) (implication f g) =
      funHom (product (representable C c) f) g :=
  funHom_representable C c (implication f g)

/-! ### The adjunction fails for general copresheaves -/

/-- The constant function with value `a` is a copresheaf. -/
def constCopresheaf (C : VCategory I Obj) (a : I) : Copresheaf C :=
  Copresheaf.ofMulLe (fun _ => a) fun _ _ => unitInterval.mul_le_right

/-- The value `1/2` of `[0, 1]`. -/
def halfValue : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The value `1/4` of `[0, 1]`. -/
def quarterValue : I := ⟨1 / 4, by norm_num, by norm_num⟩

/-- `[1/2, 1/4] = 1/2`. -/
theorem ihom_half_quarter : ihom halfValue quarterValue = halfValue := by
  apply Subtype.ext
  rw [coe_ihom _ (by norm_num [halfValue])]
  norm_num [halfValue, quarterValue]

/-- `1/2` is not at most `1/4`. -/
theorem not_half_le_quarter : ¬ halfValue ≤ quarterValue := by
  intro h
  have : (1 / 2 : ℝ) ≤ 1 / 4 := h
  norm_num at this

/-- With `f = 1/2` and `g = 1/4` constant, `[f, g](c) ≥ 1/2` at every `c`. Each term
`[min {C(c, d), 1/2}, 1/4]` is at least `[1/2, 1/4] = 1/2`. -/
theorem half_le_implication_const (c : Obj) :
    halfValue ≤ implication (constCopresheaf C halfValue) (constCopresheaf C quarterValue) c := by
  rw [implication_apply]
  refine le_iInf fun d => ?_
  exact ihom_half_quarter.symm.le.trans (ihom_anti_left _ (min_le_right _ _))

/-- **The adjunction `Ĉ(h × f, g) = Ĉ(h, [f, g])` fails** in every `[0, 1]`-category with an
object, for `h = f = 1/2` and `g = 1/4`. The left side is `1/2`; the right side is `1`. So `L̂`
is not enriched Cartesian closed with respect to `×` and `[-, -]` of Section 4. -/
theorem not_adjunction [Nonempty Obj] :
    ∃ h f g : Copresheaf C, funHom (product h f) g ≠ funHom h (implication f g) := by
  refine ⟨constCopresheaf C halfValue, constCopresheaf C halfValue,
    constCopresheaf C quarterValue, fun heq => ?_⟩
  have right : funHom (constCopresheaf C halfValue) (implication (constCopresheaf C halfValue)
      (constCopresheaf C quarterValue)) = 1 := by
    refine le_antisymm (unitInterval.le_one _) (le_funHom_iff.2 fun c => ?_)
    rw [one_mul]
    exact half_le_implication_const c
  have left : funHom (product (constCopresheaf C halfValue) (constCopresheaf C halfValue))
      (constCopresheaf C quarterValue) = ihom halfValue quarterValue := by
    have hx : ∀ x : Obj, ihom (product (constCopresheaf C halfValue)
        (constCopresheaf C halfValue) x) (constCopresheaf C quarterValue x) =
        ihom halfValue quarterValue := fun x => by
      rw [product_apply]
      exact congrArg (fun a => ihom a quarterValue) (min_self halfValue)
    change ⨅ x, ihom (product (constCopresheaf C halfValue) (constCopresheaf C halfValue) x)
      (constCopresheaf C quarterValue x) = _
    simp only [hx]
    exact iInf_const
  rw [right, left, ihom_half_quarter] at heq
  have h2 : (1 : ℝ) = 1 / 2 := congrArg Subtype.val heq.symm
  norm_num at h2

/-- **Modus ponens for the categorical product fails**: `min {[f, g](c), f(c)} ≤ g(c)` is false
for `f = 1/2`, `g = 1/4`. The true statement multiplies: `implication_mul_le`. -/
theorem not_product_implication_le [Nonempty Obj] :
    ∃ f g : Copresheaf C, ¬ ∀ c, product (implication f g) f c ≤ g c := by
  refine ⟨constCopresheaf C halfValue, constCopresheaf C quarterValue, fun h => ?_⟩
  obtain ⟨c⟩ := ‹Nonempty Obj›
  have h1 := h c
  rw [product_apply] at h1
  have h2 : halfValue ≤ min (implication (constCopresheaf C halfValue)
      (constCopresheaf C quarterValue) c) halfValue :=
    le_min (half_le_implication_const c) le_rfl
  exact not_half_le_quarter (h2.trans h1)

/-- **A wording point in the proof of Lemma 5.** The paper calls the step
`C(c, d) a ≤ b` to `C(c, d) (a × e) ≤ (b × e)` an equivalence. Only the forward direction is
true, and only the forward direction is used. With `C(c, d) = 1`, `e = 0`, `a = 1/2`, `b = 1/4`
the right side holds and the left side fails. This is not an error of a stated result. -/
theorem lemma5_step_not_equivalence :
    ¬ ∀ a b e : I, a ≤ b ↔ min a e ≤ min b e := fun h => by
  have := (h halfValue quarterValue 0).2 (by simp)
  exact not_half_le_quarter this

/-! ### The adjunction fails for every syntax category -/

/-- **Section 4.4 fails in every language model.** `L̂` is not enriched Cartesian closed. Take
constant copresheaves; the proof of `not_adjunction` applies since `L` has an object. -/
theorem not_adjunction_syntax {A : Type*} [Fintype A] {N : ℕ} (p : LanguageModel A)
    [Nonempty (Text A N)] :
    ∃ h f g : Copresheaf (p.syntaxCategory (N := N)),
      funHom (product h f) g ≠ funHom h (implication f g) :=
  not_adjunction

end EnrichedLanguage
