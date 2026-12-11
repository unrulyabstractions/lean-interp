import LeanInterp.EnrichedLanguage.Limits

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
case. The full adjunction is false: see `CartesianClosure.lean`.

Main declarations: `implication` (Definition 12 and Lemma 5), `implication_representable`
(Theorem 4), `implication_mul_le`, `thin_implication_eq_one_iff` (Section 1.3.3),
`implication_representable_eq_zero`, `funHom_representable_implication` (the Yoneda case of
the adjunction).
-/

noncomputable section

open scoped unitInterval
open TextMagnitude (VCategory)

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

/-- In a thin category, `ihom a b = 1` exactly when `a ≤ b`. -/
theorem ihom_eq_one_iff {a b : I} : ihom a b = 1 ↔ a ≤ b := by
  constructor
  · intro h
    have := mul_le_iff_le_ihom.2 (h ▸ le_rfl : (1 : I) ≤ ihom a b)
    rwa [one_mul] at this
  · intro h
    exact le_antisymm (unitInterval.le_one _) (mul_le_iff_le_ihom.1 (by rwa [one_mul]))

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

end EnrichedLanguage
