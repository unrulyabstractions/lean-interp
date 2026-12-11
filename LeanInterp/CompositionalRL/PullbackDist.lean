import LeanInterp.CompositionalRL.FinDist
import Mathlib.Tactic.FieldSimp

/-!
# The conditional product of two distributions (equation (10))

Paper: Bakirtzis, Savvas, Topcu, arXiv 2208.13687, equation (10) and Proposition 12.

Let `μ₁` be a distribution on `S₁` and `μ₂` one on `S₂`. Let `f₁ : S₁ → S₃` and `f₂ : S₂ → S₃`
send them to the same distribution `μ₃` on `S₃`. The **conditional product** puts on a pair
`(s₁, s₂)` with `f₁ s₁ = f₂ s₂` the weight
`ν(s₁, s₂) = μ₁(s₁) μ₂(s₂) / μ₃(f₁ s₁)`.
Given the value in `S₃`, the two coordinates are independent. The two marginals of `ν` are `μ₁`
and `μ₂` (Proposition 12). This is how the paper builds the transition of a pullback of MDPs.

Main declarations:

* `FinDist.condProd`: `ν` as a distribution on `S₁ × S₂`.
* `FinDist.map_fst_condProd`, `FinDist.map_snd_condProd`: **Proposition 12**, the marginals.
* `FinDist.pbDist`: `ν` as a distribution on the fiber product `S₁ ×_{S₃} S₂`.
-/

open Finsupp Finset

namespace LeanInterp.CompositionalRL

namespace FinDist

variable {S₁ S₂ S₃ : Type*} (f₁ : S₁ → S₃) (f₂ : S₂ → S₃) (μ₁ : FinDist S₁) (μ₂ : FinDist S₂)

open Classical in
/-- The weight of equation (10): `μ₁(s₁) μ₂(s₂) / μ₃(f₁ s₁)` on glued pairs, and `0` elsewhere. -/
noncomputable def condWeight (p : S₁ × S₂) : ℝ :=
  if f₁ p.1 = f₂ p.2 then μ₁ p.1 * μ₂ p.2 / (μ₁.map f₁) (f₁ p.1) else 0

/-- The weights of the conditional product are nonnegative. -/
theorem condWeight_nonneg (p : S₁ × S₂) : 0 ≤ condWeight f₁ f₂ μ₁ μ₂ p := by
  unfold condWeight
  split_ifs
  · exact div_nonneg (mul_nonneg (μ₁.nonneg _) (μ₂.nonneg _)) ((μ₁.map f₁).nonneg _)
  · exact le_rfl

/-- A nonzero conditional weight lies on the fiber product. -/
theorem condWeight_ne_zero {p : S₁ × S₂} (h : condWeight f₁ f₂ μ₁ μ₂ p ≠ 0) :
    p ∈ μ₁.weight.support ×ˢ μ₂.weight.support := by
  unfold condWeight at h
  split_ifs at h with hp
  · obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 (div_ne_zero_iff.1 h).1
    exact Finset.mem_product.2 ⟨Finsupp.mem_support_iff.2 h1, Finsupp.mem_support_iff.2 h2⟩
  · exact absurd rfl h

/-- The conditional product as a finitely supported function. -/
noncomputable def condFinsupp : (S₁ × S₂) →₀ ℝ :=
  Finsupp.onFinset (μ₁.weight.support ×ˢ μ₂.weight.support) (condWeight f₁ f₂ μ₁ μ₂)
    fun _ h => condWeight_ne_zero f₁ f₂ μ₁ μ₂ h

variable {f₁ f₂ μ₁ μ₂}

/-- A point of `S₁` has at most the weight of its image. -/
theorem le_map_apply (s : S₁) : μ₁ s ≤ (μ₁.map f₁) (f₁ s) := by
  classical
  rw [map_apply]
  by_cases hs : s ∈ μ₁.weight.support
  · exact Finset.single_le_sum (f := fun x => μ₁.weight x) (fun x _ => μ₁.nonneg x)
      (Finset.mem_filter.2 ⟨hs, rfl⟩)
  · have : μ₁ s = 0 := by simpa using hs
    rw [this]
    exact Finset.sum_nonneg fun x _ => μ₁.nonneg x

/-- **Proposition 12, first marginal.** The first marginal of the conditional product is `μ₁`. -/
theorem mapDomain_fst_condFinsupp (h : μ₁.map f₁ = μ₂.map f₂) (s₁ : S₁) :
    Finsupp.mapDomain Prod.fst (condFinsupp f₁ f₂ μ₁ μ₂) s₁ = μ₁ s₁ := by
  classical
  rw [mapDomain_apply_of_support_subset Prod.fst (condFinsupp f₁ f₂ μ₁ μ₂) _
    Finsupp.support_onFinset_subset, Finset.sum_filter, Finset.sum_product]
  have outer : ∀ a ∈ μ₁.weight.support, a ≠ s₁ →
      (∑ b ∈ μ₂.weight.support, if (a, b).1 = s₁ then condFinsupp f₁ f₂ μ₁ μ₂ (a, b) else 0)
        = 0 := fun a _ ha =>
    Finset.sum_eq_zero fun b _ => by simp [ha]
  by_cases hs : s₁ ∈ μ₁.weight.support
  · rw [Finset.sum_eq_single_of_mem s₁ hs outer]
    set c := (μ₁.map f₁) (f₁ s₁) with hc
    have inner : ∀ b, condFinsupp f₁ f₂ μ₁ μ₂ (s₁, b)
        = if f₂ b = f₁ s₁ then μ₁ s₁ * μ₂ b / c else 0 := fun b => by
      simp only [condFinsupp, Finsupp.onFinset_apply, condWeight, eq_comm (a := f₁ s₁)]
      rfl
    simp only [inner, ite_true]
    rw [← Finset.sum_filter]
    have hsum : ∑ b ∈ μ₂.weight.support with f₂ b = f₁ s₁, μ₁ s₁ * μ₂ b / c
        = μ₁ s₁ / c * ((μ₂.map f₂) (f₁ s₁)) := by
      rw [map_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [hsum, ← h]
    have hpos : μ₁ s₁ ≠ 0 := Finsupp.mem_support_iff.1 hs
    have hc0 : c ≠ 0 := ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne (μ₁.nonneg s₁) hpos.symm)
      (le_map_apply (f₁ := f₁) (μ₁ := μ₁) s₁))
    field_simp
    rfl
  · have h0 : μ₁ s₁ = 0 := by simpa using hs
    rw [h0]
    exact Finset.sum_eq_zero fun a ha => by
      have hne : a ≠ s₁ := fun e => hs (e ▸ ha)
      exact outer a ha hne

/-- **Proposition 12, second marginal.** The second marginal is `μ₂`. -/
theorem mapDomain_snd_condFinsupp (h : μ₁.map f₁ = μ₂.map f₂) (s₂ : S₂) :
    Finsupp.mapDomain Prod.snd (condFinsupp f₁ f₂ μ₁ μ₂) s₂ = μ₂ s₂ := by
  classical
  rw [mapDomain_apply_of_support_subset Prod.snd (condFinsupp f₁ f₂ μ₁ μ₂) _
    Finsupp.support_onFinset_subset, Finset.sum_filter, Finset.sum_product_right]
  have outer : ∀ b ∈ μ₂.weight.support, b ≠ s₂ →
      (∑ a ∈ μ₁.weight.support, if (a, b).2 = s₂ then condFinsupp f₁ f₂ μ₁ μ₂ (a, b) else 0)
        = 0 := fun b _ hb =>
    Finset.sum_eq_zero fun a _ => by simp [hb]
  by_cases hs : s₂ ∈ μ₂.weight.support
  · rw [Finset.sum_eq_single_of_mem s₂ hs outer]
    set c := (μ₂.map f₂) (f₂ s₂) with hc
    have inner : ∀ a, condFinsupp f₁ f₂ μ₁ μ₂ (a, s₂)
        = if f₁ a = f₂ s₂ then μ₁ a * μ₂ s₂ / (μ₁.map f₁) (f₁ a) else 0 := fun a => by
      simp only [condFinsupp, Finsupp.onFinset_apply, condWeight]
    have inner' : ∀ a, condFinsupp f₁ f₂ μ₁ μ₂ (a, s₂)
        = if f₁ a = f₂ s₂ then μ₁ a * μ₂ s₂ / c else 0 := fun a => by
      rw [inner a]
      by_cases ha : f₁ a = f₂ s₂
      · simp only [ha, ite_true, hc, ← h]
      · simp [ha]
    simp only [inner', ite_true]
    rw [← Finset.sum_filter]
    have hsum : ∑ a ∈ μ₁.weight.support with f₁ a = f₂ s₂, μ₁ a * μ₂ s₂ / c
        = μ₂ s₂ / c * ((μ₁.map f₁) (f₂ s₂)) := by
      rw [map_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hsum, h]
    have hpos : μ₂ s₂ ≠ 0 := Finsupp.mem_support_iff.1 hs
    have hc0 : c ≠ 0 := ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne (μ₂.nonneg s₂) hpos.symm)
      (le_map_apply (f₁ := f₂) (μ₁ := μ₂) s₂))
    field_simp
    rfl
  · have h0 : μ₂ s₂ = 0 := by simpa using hs
    rw [h0]
    exact Finset.sum_eq_zero fun b hb => by
      have hne : b ≠ s₂ := fun e => hs (e ▸ hb)
      exact outer b hb hne

/-- **The conditional product** `ν` of equation (10), as a distribution on `S₁ × S₂`. It is
nonnegative by construction. Its total mass is `1` because its first marginal is `μ₁`. -/
noncomputable def condProd (h : μ₁.map f₁ = μ₂.map f₂) : FinDist (S₁ × S₂) where
  weight := condFinsupp f₁ f₂ μ₁ μ₂
  nonneg p := condWeight_nonneg f₁ f₂ μ₁ μ₂ p
  total := by
    have hmarg : Finsupp.mapDomain Prod.fst (condFinsupp f₁ f₂ μ₁ μ₂) = μ₁.weight :=
      Finsupp.ext fun s => mapDomain_fst_condFinsupp h s
    have hsum := Finsupp.sum_mapDomain_index
      (f := Prod.fst) (s := condFinsupp f₁ f₂ μ₁ μ₂) (h := fun _ p => p)
      (fun _ => rfl) (fun _ _ _ => rfl)
    rw [hmarg] at hsum
    rw [← hsum]
    exact μ₁.total

/-- **Proposition 12, first marginal**, as a pushforward. -/
theorem map_fst_condProd (h : μ₁.map f₁ = μ₂.map f₂) : (condProd h).map Prod.fst = μ₁ :=
  FinDist.ext (mapDomain_fst_condFinsupp h)

/-- **Proposition 12, second marginal**, as a pushforward. -/
theorem map_snd_condProd (h : μ₁.map f₁ = μ₂.map f₂) : (condProd h).map Prod.snd = μ₂ :=
  FinDist.ext (mapDomain_snd_condFinsupp h)

/-- The weight of the conditional product at a pair. -/
theorem condProd_apply (h : μ₁.map f₁ = μ₂.map f₂) (p : S₁ × S₂) :
    condProd h p = condWeight f₁ f₂ μ₁ μ₂ p := rfl

/-- The conditional product vanishes off the fiber product. -/
theorem condProd_eq_zero (h : μ₁.map f₁ = μ₂.map f₂) {p : S₁ × S₂} (hp : f₁ p.1 ≠ f₂ p.2) :
    condProd h p = 0 := by
  classical
  simp [condProd_apply, condWeight, hp]

/-- **The conditional product on the fiber product** `S₁ ×_{S₃} S₂`. -/
noncomputable def pbDist (h : μ₁.map f₁ = μ₂.map f₂) : FinDist {p : S₁ × S₂ // f₁ p.1 = f₂ p.2} :=
  (condProd h).comap Subtype.val Subtype.val_injective fun p hp =>
    Set.mem_range.2 ⟨⟨p, by_contra fun hne => hp (condProd_eq_zero h hne)⟩, rfl⟩

/-- Pushing `pbDist` forward along the inclusion of the fiber product gives the conditional
product on `S₁ × S₂`. -/
theorem map_val_pbDist (h : μ₁.map f₁ = μ₂.map f₂) : (pbDist h).map Subtype.val = condProd h :=
  map_comap _ _ _ _

/-- The weight of `pbDist` at a glued pair is `μ₁(s₁) μ₂(s₂) / μ₃(f₁ s₁)`. -/
theorem pbDist_apply (h : μ₁.map f₁ = μ₂.map f₂) (p : {p : S₁ × S₂ // f₁ p.1 = f₂ p.2}) :
    pbDist h p = μ₁ p.val.1 * μ₂ p.val.2 / (μ₁.map f₁) (f₁ p.val.1) := by
  classical
  change Finsupp.comapDomain Subtype.val _ _ p = _
  rw [Finsupp.comapDomain_apply]
  change condWeight f₁ f₂ μ₁ μ₂ p.val = _
  simp [condWeight, p.property]

/-- **Proposition 12.** Pushing `pbDist` forward along the first projection gives `μ₁`. -/
theorem map_fst_pbDist (h : μ₁.map f₁ = μ₂.map f₂) :
    (pbDist h).map (fun p => p.val.1) = μ₁ := by
  have : (fun p : {p : S₁ × S₂ // f₁ p.1 = f₂ p.2} => p.val.1) = Prod.fst ∘ Subtype.val := rfl
  rw [this, map_comp, map_val_pbDist, map_fst_condProd]

/-- **Proposition 12.** Pushing `pbDist` forward along the second projection gives `μ₂`. -/
theorem map_snd_pbDist (h : μ₁.map f₁ = μ₂.map f₂) :
    (pbDist h).map (fun p => p.val.2) = μ₂ := by
  have : (fun p : {p : S₁ × S₂ // f₁ p.1 = f₂ p.2} => p.val.2) = Prod.snd ∘ Subtype.val := rfl
  rw [this, map_comp, map_val_pbDist, map_snd_condProd]

end FinDist

end LeanInterp.CompositionalRL
