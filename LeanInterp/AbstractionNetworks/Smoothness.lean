import LeanInterp.AbstractionNetworks.CKExamples

/-!
# Hyper-parameters and smoothness (D'Acunto, Di Lorenzo and Barbarossa, Sections 6.7 and 6.8)

**Section 6.7** discusses how the aggregation `α_e`, assimilation `β_{i,e}` and update `λ_i`
shape the diffusion. We prove its two precise claims.

* With `λ_i = 1` at every node the CK is stationary: every cochain is fixed
  (`CausalAbstractionNetwork.isFixed_of_update_one`, in `CK`).
* Zeroing the parameters of an edge removes it (`ckLaplacian_removeEdges`). The paper zeroes both
  the aggregation and the assimilation parameters. Zeroing the assimilation weights at both ends
  suffices: the aggregation parameter of an edge only matters through its assimilation weights.

**Section 6.8** measures smoothness by a discrepancy between each coarse CK and the abstraction of
the fine CK (Equation 41). We take any discrepancy that vanishes exactly on equal measures, such as
a divergence or a metric (`Discrepancy`).

* `smoothness_eq_zero_iff`: the smoothness functional vanishes exactly when every coarse CK is the
  abstraction of the fine CK on its edge.
* `smoothness_eq_zero_of_isGlobalSection`: Remark 26, every global section of a consistent network
  is smooth (Equation 42).
* `TwoNodesCK.smooth_not_section`: Remark 26, the converse fails.
-/

namespace AbstractionNetworks

open MeasureTheory
open scoped NNReal ENNReal

/-- A **discrepancy** between probability distributions on each value space (Section 6.8): a
nonnegative quantity, possibly infinite, that vanishes exactly on equal measures. A divergence or
a metric between distributions is an example. -/
structure Discrepancy where
  /-- The discrepancy `D(μ, ν)` between two measures on `ℝ^d`. -/
  toFun : ∀ d : ℕ, Measure (Stalk d) → Measure (Stalk d) → ℝ≥0∞
  /-- `D(μ, ν) = 0` exactly when `μ = ν`. -/
  eq_zero_iff : ∀ d μ ν, toFun d μ ν = 0 ↔ μ = ν

namespace CausalAbstractionNetwork

set_option linter.unusedSectionVars false

variable {N E : Type*} [Fintype N] [Fintype E] [DecidableEq N] {G : CausalAbstractionNetwork N E}

/-- **Equation 41, the smoothness functional:** `f(E, {V}) = Σ_e D_{V_eᵀ}(χ_j, χ_i)`, the
discrepancy between the coarse CK `χ_j` and the abstraction `(V_eᵀ)_# χ_i` of the fine CK. -/
noncomputable def smoothness (D : Discrepancy) (χ : G.CKCochain) : ℝ≥0∞ :=
  ∑ e, D.toFun _ (χ (G.coarse e)) (G.abstractPush e (χ (G.fine e)))

/-- The smoothness functional vanishes exactly when the coarse CK is the abstraction of the fine CK
on every edge. -/
theorem smoothness_eq_zero_iff (D : Discrepancy) (χ : G.CKCochain) :
    smoothness D χ = 0 ↔ ∀ e, G.abstractPush e (χ (G.fine e)) = χ (G.coarse e) := by
  rw [smoothness, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, true_implies, D.eq_zero_iff]
  exact forall_congr' fun _ ↦ eq_comm

/-- **Remark 26, first part (Equation 42).** In a consistent network every global section is
smooth. -/
theorem smoothness_eq_zero_of_isGlobalSection (hG : G.IsConsistent) (D : Discrepancy)
    {χ : G.CKCochain} (hχ : G.IsGlobalSection χ) : smoothness D χ = 0 := by
  rw [smoothness_eq_zero_iff]
  intro e
  rw [hχ e, abstractPush_embedPush hG]

/-! ## Removing an edge (Section 6.7) -/

variable (G) in
/-- The network with the edges satisfying `p` removed. -/
def removeEdges (p : E → Prop) [DecidablePred p] : CausalAbstractionNetwork N {e // ¬ p e} where
  dim := G.dim
  fine e := G.fine e
  coarse e := G.coarse e
  embedding e := G.embedding e

/-- The parameters restricted to the remaining edges. The assimilation weights still sum to one
when the removed edges carry zero assimilation weight. -/
noncomputable def CKParams.removeEdges (P : CKParams G) (p : E → Prop) [DecidablePred p]
    (hzero : ∀ e, p e → P.assimFine e = 0 ∧ P.assimCoarse e = 0) :
    CKParams (G.removeEdges p) where
  aggregation e := P.aggregation e
  aggregation_le e := P.aggregation_le e
  assimFine e := P.assimFine e
  assimCoarse e := P.assimCoarse e
  assim_sum v := by
    have key : ∀ (f : E → N) (c : E → ℝ≥0), (∀ e, p e → c e = 0) →
        ∑ e ∈ Finset.univ.filter (fun e : {e // ¬ p e} ↦ f e = v), c e =
          ∑ e ∈ Finset.univ.filter (fun e ↦ f e = v), c e := by
      intro f c hc
      rw [Finset.sum_filter, Finset.sum_filter,
        ← Fintype.sum_subtype_add_sum_subtype p (fun e ↦ if f e = v then c e else 0)]
      have hz : ∑ a : {x // p x}, (if f a = v then c a else 0) = 0 :=
        Finset.sum_eq_zero (fun a _ ↦ by simp [hc a a.2])
      rw [hz, zero_add]
    have h1 := key G.fine P.assimFine (fun e he ↦ (hzero e he).1)
    have h2 := key G.coarse P.assimCoarse (fun e he ↦ (hzero e he).2)
    show ∑ e ∈ Finset.univ.filter (fun e : {e // ¬ p e} ↦ G.fine e = v), P.assimFine e +
      ∑ e ∈ Finset.univ.filter (fun e : {e // ¬ p e} ↦ G.coarse e = v), P.assimCoarse e = 1
    rw [h1, h2]
    exact P.assim_sum v
  update := P.update
  update_le := P.update_le

/-- **Section 6.7: zeroing the assimilation weights of an edge removes it.** If the edges
satisfying `p` carry zero assimilation weight at both ends, the CK Laplacian equals the CK
Laplacian of the network without them, whatever their aggregation parameters. -/
theorem ckLaplacian_removeEdges (P : CKParams G) (p : E → Prop) [DecidablePred p]
    (hzero : ∀ e, p e → P.assimFine e = 0 ∧ P.assimCoarse e = 0) (χ : G.CKCochain) :
    ckLaplacian (P.removeEdges p hzero) χ = ckLaplacian P χ := by
  funext i
  simp only [ckLaplacian]
  have hsum : ∀ (F : E → Measure (Stalk (G.dim i))), (∀ e, p e → F e = 0) →
      ∑ e : {e // ¬ p e}, F e = ∑ e, F e := by
    intro F hF
    have hz : ∑ a : {x // p x}, F a = 0 := Finset.sum_eq_zero (fun a _ ↦ hF a a.2)
    rw [← Fintype.sum_subtype_add_sum_subtype p F, hz, zero_add]
  have h1 := hsum (fun e ↦ P.assimFine e • atNode i (G.fine e) (ckCoboundary P χ e))
    (fun e he ↦ by simp [(hzero e he).1])
  have h2 := hsum (fun e ↦ P.assimCoarse e •
      atNode i (G.coarse e) (G.abstractPush e (ckCoboundary P χ e)))
    (fun e he ↦ by simp [(hzero e he).2])
  rw [← h1, ← h2]
  rfl

end CausalAbstractionNetwork

namespace TwoNodesCK

open CausalAbstractionNetwork Examples.TwoNodes

/-- **Remark 26, second part: smooth does not imply global section.** On the consistent two-node
network, the cochain `chi` (fine `δ_{(4/5,-3/5)}`, coarse `δ_0`) has smoothness zero for every
discrepancy, but it is not a global section. -/
theorem smooth_not_section (D : Discrepancy) :
    smoothness D chi = 0 ∧ ¬ network.IsGlobalSection chi :=
  ⟨(smoothness_eq_zero_iff D chi).2 chi_smooth, chi_not_isGlobalSection⟩

end TwoNodesCK

end AbstractionNetworks
