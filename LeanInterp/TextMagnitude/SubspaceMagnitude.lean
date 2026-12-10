import LeanInterp.TextMagnitude.MagnitudeFormula

/-!
# The magnitude of the texts that extend a prompt (Remark 3.12)

Fix a text `x`. The texts that extend `x` form the up-set `L_x`. Keeping the distances of
`M` between them gives a smaller generalized metric space `M_x`. Its zeta matrix is the
restriction of `ζ_t` to `L_x × L_x`.

The inverse also restricts. The reason is that `ζ_t` and `ζ_t⁻¹` vanish below the diagonal
of the prefix order: their entry at `(y, z)` is `0` unless `y ≤ z`. So a product of two such
matrices, at a pair inside `L_x`, only sums over texts inside `L_x`.

Summing the rows of the restricted inverse as in Proposition 3.10 gives

`Mag(tM_x) = (t - 1) ∑_{y ∈ ob(M_x) \ T(x)} H_t(p_y) + #T(x)`.

Main declarations:

* `LanguageModel.subspaceCategory`: the `[0, ∞]`-category `M_x`.
* `LanguageModel.subspaceCategory_zeta`: `ζ_{M_x}` is the restriction of `ζ_M`.
* `LanguageModel.inverse_subspaceZeta`: `ζ_{M_x}⁻¹` is the restriction of `ζ_M⁻¹`.
* `LanguageModel.subspaceMagnitude_eq_tsallis`: the formula of Remark 3.12.
-/

namespace TextMagnitude

open Finset

/-! ### Restricting upper-triangular matrices to an up-set -/

namespace Text

variable {A : Type*} [Finite A] [DecidableEq A] {N : ℕ}

/-- **The restriction of a matrix to `L_x × L_x`**, where `L_x` is the set of texts that
extend `x`. -/
def restrict (x : Text A N) (M : Matrix (Text A N) (Text A N) ℝ) :
    Matrix {y // x ≤ y} {y // x ≤ y} ℝ :=
  M.submatrix Subtype.val Subtype.val

/-- **Restriction to an up-set preserves inverses.** Let `M M' = δ` and suppose `M` vanishes
from inside `L_x` to outside it: `M(y, w) = 0` when `x ≤ y` and `x ≰ w`. Then the
restrictions of `M` and `M'` to `L_x × L_x` multiply to the identity of `L_x`. -/
theorem submatrix_mul_submatrix_eq_one (x : Text A N) {M M' : Matrix (Text A N) (Text A N) ℝ}
    (hMM' : M * M' = 1) (hM : ∀ y w, x ≤ y → ¬ x ≤ w → M y w = 0) :
    restrict x M * restrict x M' = 1 := by
  ext y z
  have hfull := congrFun (congrFun hMM' y.val) z.val
  rw [Matrix.mul_apply] at hfull
  have hone : (1 : Matrix {y // x ≤ y} {y // x ≤ y} ℝ) y z = (1 : Matrix _ _ ℝ) y.val z.val := by
    simp only [Matrix.one_apply, Subtype.ext_iff]
  rw [Matrix.mul_apply, hone, ← hfull]
  simp only [restrict, Matrix.submatrix_apply]
  rw [← Finset.sum_subtype (extensions x) (fun w => mem_extensions)
    (fun w => M y.val w * M' w z.val)]
  refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
  rw [hM y.val w y.property (mem_extensions.not.1 hw), zero_mul]

end Text

/-! ### The metric space `M_x` -/

namespace LanguageModel

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ} (p : LanguageModel A)

/-- **The `[0, ∞]`-category `M_x`** (Remark 3.12). Its objects are the texts `y` that extend
`x`, and its hom-objects are those of `M`: `M_x(y, z) = M(y, z) = -ln π(z | y)`. Identities and
composition hold because they hold in `M`. -/
noncomputable def subspaceCategory (x : Text A N) : VCategory LawvereBase {y // x ≤ y} where
  hom y z := p.lawvereCategory.hom y.val z.val
  one_le_hom_self y := p.lawvereCategory.one_le_hom_self y.val
  hom_mul_hom_le y z w := p.lawvereCategory.hom_mul_hom_le y.val z.val w.val

omit [DecidableEq A] in
/-- **The zeta matrix of `M_x` is the restriction of `ζ_M`** (Remark 3.12):
`ζ_{M_x} = ζ_M |_{ob(M_x) × ob(M_x)}`. (The paper calls this "its magnitude function", which
is a slip for its zeta function.) -/
theorem subspaceCategory_zeta (x : Text A N) (t : ℝ) :
    (p.subspaceCategory x).zeta (expSize t) = Text.restrict x (p.zeta t) :=
  rfl

/-- `ζ_t⁻¹(y, z) = 0` unless `y ≤ z`. -/
theorem zetaInverse_eq_zero_of_not_le (t : ℝ) {y z : Text A N} (h : ¬ y ≤ z) :
    p.zetaInverse t y z = 0 := by
  have hne : z ≠ y := by rintro rfl; exact h le_rfl
  have hcov : ¬ y ⋖ z := fun hc => h hc.lt.le
  simp [zetaInverse, hne, hcov]

omit [DecidableEq A] in
/-- `ζ_t(y, z) = 0` unless `y ≤ z`, for `t > 0`. -/
theorem zeta_eq_zero_of_not_le {t : ℝ} (ht : 0 < t) {y z : Text A N} (h : ¬ y ≤ z) :
    p.zeta t y z = 0 := by
  rw [p.zeta_apply ht, p.prob_of_not_le h, Real.zero_rpow ht.ne']

/-- The restriction of `ζ_t` times the restriction of `ζ_t⁻¹` is the identity of `L_x`. -/
theorem subspaceZeta_mul_subspaceZetaInverse {t : ℝ} (ht : 0 < t) (x : Text A N) :
    Text.restrict x (p.zeta t) * Text.restrict x (p.zetaInverse t) = 1 :=
  Text.submatrix_mul_submatrix_eq_one x (p.zeta_mul_zetaInverse ht) fun _ _ hy hw =>
    p.zeta_eq_zero_of_not_le ht fun hyw => hw (hy.trans hyw)

/-- **The inverse of `ζ_{M_x}` is the restriction of `ζ_M⁻¹`** (Remark 3.12):
`ζ_{M_x}⁻¹ = ζ_M⁻¹ |_{ob(M_x) × ob(M_x)}`, for `t > 0`. -/
theorem inverse_subspaceZeta {t : ℝ} (ht : 0 < t) (x : Text A N) :
    Ring.inverse ((p.subspaceCategory x).zeta (expSize t)) =
      Text.restrict x (Ring.inverse (p.zeta t)) := by
  have hright := p.subspaceZeta_mul_subspaceZetaInverse ht x
  rw [p.inverse_zeta_eq_zetaInverse ht, subspaceCategory_zeta]
  exact Ring.inverse_unit ⟨_, _, hright, mul_eq_one_comm.1 hright⟩

/-- **Remark 3.12.** For `t > 0`, the magnitude function of `M_x` is
`Mag(tM_x) = (t - 1) ∑_{y ∈ ob(M_x) \ T(x)} H_t(p_y) + #T(x)`.
Here `ob(M_x) = L_x` and `T(x)` is the set of terminating states that extend `x`. The
formula holds for every text `x`. For a finished `x` both sides are `1`. -/
theorem subspaceMagnitude_eq_tsallis {t : ℝ} (ht : 0 < t) (x : Text A N) :
    (p.subspaceCategory x).magnitude (expSize t) =
      (t - 1) * ∑ y ∈ x.extensions \ x.terminatingStates, tsallisEntropy t (p.next y.body) +
        x.terminatingStates.card := by
  have hrow : ∀ y : {y // x ≤ y},
      ∑ z : {z // x ≤ z}, p.zetaInverse t y.val z.val = ∑ z, p.zetaInverse t y.val z := by
    intro y
    rw [← Finset.sum_subtype (Text.extensions x) fun z => Text.mem_extensions]
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
    exact p.zetaInverse_eq_zero_of_not_le t fun hyz =>
      hz (Text.mem_extensions.2 (y.property.trans hyz))
  have hnonterminal : x.extensions.filter (fun y => ¬ y.IsTerminal) =
      x.extensions \ x.terminatingStates := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_sdiff, Text.mem_extensions,
      Text.mem_terminatingStates, not_and]
    exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 h.1⟩⟩
  have hterminal : x.extensions.filter Text.IsTerminal = x.terminatingStates := by
    ext y
    simp only [Finset.mem_filter, Text.mem_extensions, Text.mem_terminatingStates]
  change ∑ y, ∑ z, Ring.inverse ((p.subspaceCategory x).zeta (expSize t)) y z = _
  rw [p.inverse_subspaceZeta ht, p.inverse_zeta_eq_zetaInverse ht]
  simp only [Text.restrict, Matrix.submatrix_apply, hrow]
  rw [← Finset.sum_subtype (Text.extensions x) (fun z => Text.mem_extensions)
      (fun y => ∑ z, p.zetaInverse t y z),
    p.sum_rows_zetaInverse_eq_tsallis, hnonterminal, hterminal]

/-- **Sanity check: `M_⊥ = M`.** Every text extends `⊥`, so Remark 3.12 at `x = ⊥` gives back
Proposition 3.10. -/
theorem subspaceMagnitude_root (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    (p.subspaceCategory (Text.root hN)).magnitude (expSize t) = p.magnitudeFunction (N := N) t := by
  have hsets : (Text.root hN : Text A N).extensions \ (Text.root hN).terminatingStates =
      Text.nonterminal := by
    ext y
    simp [Text.mem_extensions, Text.mem_terminatingStates, Text.mem_nonterminal, Text.root_le]
  rw [p.subspaceMagnitude_eq_tsallis ht, p.magnitudeFunction_eq_tsallis hN ht, hsets]

end LanguageModel

end TextMagnitude
