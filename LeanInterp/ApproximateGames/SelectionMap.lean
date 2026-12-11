import LeanInterp.ApproximateGames.Basic

/-!
# Maps of selection functions and functoriality of approximation (Ghani, Sections 2.3 and 3)

A map of selection functions is a lens `α : (X, V) → (X', V')` that sends optimal moves of `t`
back to optimal moves of `s`. It runs contravariantly on moves: if `α x` is optimal for `k`,
then `x` is optimal for the pulled-back utility function `k α` (Definition 2.7).

The approximation `T_ε` acts on these maps only if the lens does not inflate differences of
utilities. We therefore work with **short** lens maps (Definition 3.3). Short lens maps preserve
closeness (Lemma 3.4), and so every map `s → t` of selection functions is also a map
`T_ε s → T_ε t` (Lemma 3.5). This makes `T_ε` an endofunctor.

## Main declarations

* `ShortLens`, `ShortLens.pull`, `ShortLens.id`, `ShortLens.comp`: Definitions 2.4 and 3.3.
* `ShortLens.close_pull`: Lemma 3.4.
* `SelMap`, `SelMap.id`, `SelMap.comp`: Definition 2.7 with short lenses.
* `SelMap.approx`: Lemma 3.5, with `SelMap.approx_id` and `SelMap.approx_comp` for functoriality.
* `argmaxHalf`, `argmaxHalf_approx`: a concrete map and its approximation.
* `expanding_back_not_approximable`: why shortness is needed.
-/

open scoped ENNReal

namespace ApproximateGames

variable {X V X' V' X'' V'' : Type*}
  [PseudoEMetricSpace V] [PseudoEMetricSpace V'] [PseudoEMetricSpace V'']

/-- A **short lens map** `(X, V) → (X', V')` (Definitions 2.4 and 3.3). The forward part sends a
move to a move. The backward part sends, at each move `x`, a utility on the target to a utility
on the source, and never increases distances. -/
structure ShortLens (X V X' V' : Type*) [PseudoEMetricSpace V] [PseudoEMetricSpace V'] where
  /-- The forward map on moves, `α₀`. -/
  fwd : X → X'
  /-- The backward map on utilities, `α₁ (x, −)`. -/
  back : X → V' → V
  /-- Shortness: the backward map does not expand distances. -/
  short : ∀ x v w, edist (back x v) (back x w) ≤ edist v w

/-- **Pulling a utility function back along a lens**, the paper's `k α`. It sends a move `x` to
the backward image of the utility `k (α x)` of the forward move. -/
def ShortLens.pull (α : ShortLens X V X' V') (k : X' → V') : X → V :=
  fun x => α.back x (k (α.fwd x))

/-- The identity lens. -/
def ShortLens.id (X V : Type*) [PseudoEMetricSpace V] : ShortLens X V X V where
  fwd := _root_.id
  back _ v := v
  short _ _ _ := le_rfl

/-- The composite of lenses. Moves go forward through `α` then `β`. Utilities go back through `β`
then `α`. -/
def ShortLens.comp (β : ShortLens X' V' X'' V'') (α : ShortLens X V X' V') :
    ShortLens X V X'' V'' where
  fwd := β.fwd ∘ α.fwd
  back x v := α.back x (β.back (α.fwd x) v)
  short x v w := (α.short x _ _).trans (β.short (α.fwd x) v w)

theorem ShortLens.pull_id (k : X → V) : (ShortLens.id X V).pull k = k := rfl

theorem ShortLens.pull_comp (β : ShortLens X' V' X'' V'') (α : ShortLens X V X' V')
    (k : X'' → V'') : (β.comp α).pull k = α.pull (β.pull k) := rfl

/-- **Lemma 3.4.** A short lens map preserves closeness of utility functions: pulling back two
`ε`-close utility functions gives two `ε`-close utility functions. -/
theorem ShortLens.close_pull (α : ShortLens X V X' V') {ε : ℝ≥0∞} {k k' : X' → V'}
    (h : Close ε k k') : Close ε (α.pull k) (α.pull k') :=
  fun x => (α.short x _ _).trans (h (α.fwd x))

/-- A **map of selection functions** (Definition 2.7), over a short lens. If `α x` is optimal for
`k` in `t`, then `x` is optimal for `k α` in `s`. -/
structure SelMap (s : SelFun X V) (t : SelFun X' V') where
  /-- The underlying short lens map. -/
  lens : ShortLens X V X' V'
  /-- The contravariant condition `α x ∈ t k ⇒ x ∈ s (k α)`. -/
  cond : ∀ (k : X' → V') (x : X), lens.fwd x ∈ t k → x ∈ s (lens.pull k)

/-- The identity map of a selection function. -/
def SelMap.id (s : SelFun X V) : SelMap s s where
  lens := ShortLens.id X V
  cond _ _ h := h

/-- Composition of maps of selection functions. -/
def SelMap.comp {s : SelFun X V} {t : SelFun X' V'} {u : SelFun X'' V''}
    (g : SelMap t u) (f : SelMap s t) : SelMap s u where
  lens := g.lens.comp f.lens
  cond k x h := f.cond (g.lens.pull k) x (g.cond k (f.lens.fwd x) h)

/-- **Lemma 3.5.** A map `s → t` of selection functions is also a map `T_ε s → T_ε t`, over the
same lens. The proof moves the witness `k₁` with `k ∼ε k₁` through the lens, using Lemma 3.4. -/
def SelMap.approx {s : SelFun X V} {t : SelFun X' V'} (ε : ℝ≥0∞) (f : SelMap s t) :
    SelMap (SelFun.approx ε s) (SelFun.approx ε t) where
  lens := f.lens
  cond _ x := fun ⟨k₁, hk₁, hx⟩ =>
    ⟨f.lens.pull k₁, f.lens.close_pull hk₁, f.cond k₁ x hx⟩

/-- **Functoriality of `T_ε`, identities.** -/
theorem SelMap.approx_id (ε : ℝ≥0∞) (s : SelFun X V) :
    (SelMap.id s).approx ε = SelMap.id (SelFun.approx ε s) := rfl

/-- **Functoriality of `T_ε`, composition.** -/
theorem SelMap.approx_comp {s : SelFun X V} {t : SelFun X' V'} {u : SelFun X'' V''}
    (ε : ℝ≥0∞) (g : SelMap t u) (f : SelMap s t) :
    (g.comp f).approx ε = (g.approx ε).comp (f.approx ε) := rfl

/-! ### An example map -/

/-- The lens that keeps each move and halves utilities. Halving is short. -/
noncomputable def halfLens (X : Type*) : ShortLens X ℝ X ℝ where
  fwd := _root_.id
  back _ v := v / 2
  short _ v w := by
    rw [edist_dist, edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_two]
    linarith [abs_nonneg (v - w)]

/-- **A concrete map of selection functions.** An `argmax` move of `k` is an `argmax` move of
`k / 2`. So halving the utility is a map `argmax → argmax`. -/
noncomputable def argmaxHalf (X : Type*) :
    SelMap (argmax : SelFun X ℝ) (argmax : SelFun X ℝ) where
  lens := halfLens X
  cond _ x h x' := by
    have := h x'
    simp only [ShortLens.pull, halfLens, _root_.id] at this ⊢
    linarith

/-- **Example for Lemma 3.5.** Move `0` is `ε`-optimal for the utility `0, 1, 3` when
`ε = 3/2`. The map `T_ε` of the halving map then says that move `0` is also `ε`-optimal for the
halved utility `0, 1/2, 3/2`. -/
theorem argmaxHalf_approx :
    (0 : Fin 3) ∈ SelFun.approx (ENNReal.ofReal (3 / 2)) argmax exampleUtility ∧
    (0 : Fin 3) ∈ SelFun.approx (ENNReal.ofReal (3 / 2)) argmax
      ((argmaxHalf (Fin 3)).lens.pull exampleUtility) :=
  have h := example_argmax.2.2.2.2
  ⟨h, ((argmaxHalf (Fin 3)).approx _).cond exampleUtility 0 h⟩

/-- **Why shortness is needed.** Doubling utilities is a lens whose backward part expands
distances. It still gives a map `argmax → argmax` in the sense of Definition 2.7, because an
optimal move of `k` is optimal for `2k`. But the approximation does not follow. For the utility
`0, 1` on moves `false, true`, move `false` is `1/2`-optimal (it is optimal for the nearby
utility `1/2, 1/2`). For the doubled utility `0, 2` it is not `1/2`-optimal. -/
theorem expanding_back_not_approximable :
    ∃ k : Bool → ℝ, (∀ k' x, x ∈ (argmax : SelFun Bool ℝ) k' →
        x ∈ (argmax : SelFun Bool ℝ) (fun z => 2 * k' z)) ∧
      false ∈ SelFun.approx (ENNReal.ofReal (1 / 2)) argmax k ∧
      false ∉ SelFun.approx (ENNReal.ofReal (1 / 2)) argmax (fun z => 2 * k z) := by
  refine ⟨fun z => if z then 1 else 0, fun k' x hx x' => by linarith [hx x'], ?_, ?_⟩
  · rw [approx_argmax_eq_epsArgmax (by norm_num)]
    intro z
    cases z <;> simp
  · rw [approx_argmax_eq_epsArgmax (by norm_num)]
    intro h
    have := h true
    simp at this

end ApproximateGames
