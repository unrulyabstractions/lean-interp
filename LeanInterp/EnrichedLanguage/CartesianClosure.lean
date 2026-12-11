import LeanInterp.EnrichedLanguage.Implication

/-!
# Is the semantic category Cartesian closed? (Section 4.4)

After Lemma 5 the paper writes: "`[f, -]` is enriched right adjoint to `- × f`. [...] That is,
`[f, g]` serves as an internal-hom for `L̂` making it enriched Cartesian closed." The adjunction
would say `Ĉ(h × f, g) = Ĉ(h, [f, g])` for all copresheaves `h`.

What the paper proves is this equation for **representable** `h = h^c`, where it is the Yoneda
lemma and the definition of `[f, g]` (`funHom_representable_implication`). It then says that
equality on representables gives equality for all copresheaves. That step does not follow. We
prove:

* One direction holds for every `h`: `Ĉ(h × f, g) ≤ Ĉ(h, [f, g])`
  (`funHom_product_le_funHom_implication`).
* The other direction fails in every `[0, 1]`-category with an object
  (`not_adjunction`). Take the constant copresheaves `f = h = 1/2` and `g = 1/4`. Then
  `Ĉ(h × f, g) = 1/2` but `Ĉ(h, [f, g]) = 1`.
* Modus ponens for the categorical product fails: `[f, g] × f ≤ g` is false
  (`not_product_implication_le`). The true form multiplies values:
  `[f, g](c) · f(c) ≤ g(c)` (`implication_mul_le`).

The reason is that `[0, 1]` is closed for multiplication, not for the minimum. The minimum is
the categorical product, but its right adjoint is not truncated division. Lemma 5 stays
true: `[f, g]` is a copresheaf.
-/

noncomputable section

open scoped unitInterval
open TextMagnitude (VCategory)

namespace EnrichedLanguage

variable {Obj : Type*} {C : VCategory I Obj}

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

end EnrichedLanguage
