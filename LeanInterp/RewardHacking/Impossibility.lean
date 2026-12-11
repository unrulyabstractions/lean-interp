import LeanInterp.RewardHacking.Hackability
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Unhackability is impossible on rich policy sets (Skalse et al. 2022, Theorem 1)

A reward `R` values a policy `π` by `J_R(π) = ⟨R, F π⟩`, where `F π` is the occupancy vector of
`π`. So `J_R` is a **linear** function of the occupancy vector. Skalse et al. show that if the
set of policies is rich, two unhackable non-trivial rewards must be equivalent.

The geometric reason is short. Suppose the occupancy vectors of the policy set fill a small
ball of their affine hull `L`. Inside this ball, two linear functions `J₁` and `J₂` that are not
constant must have the same level sets, otherwise some small step increases one and decreases
the other. Same level sets and no reversal make `J₂` an increasing affine function of `J₁`.

We prove this in the occupancy space, for any real normed space `V` and any linear reward
`ℓ : V →ₗ[ℝ] ℝ`. The MDP enters only through the hypothesis that the occupancy set of the
policy set contains a relatively open piece of `L`. The paper's Lemma 1 (invariance of domain)
turns an open set of policies into such a piece, and we state it as a named open claim in
`Skalse.lean`.

Main declarations:

* `ContainsRelativelyOpen`: the occupancy set contains a nonempty open piece of `L`.
* `exists_scale_mem`: from a point of such a piece one can walk a little in any direction of
  `L` and stay in the occupancy set.
* `unhackable_nontrivial_affine`: unhackable and non-trivial implies `ℓ₂ = c ℓ₁ + const` with
  `c > 0` on the occupancy set (the strong form of **Theorem 1**).
* `unhackable_nontrivial_equivalent`: **Theorem 1** (and its Corollaries 1 and 2): such rewards
  are equivalent.
-/

namespace RewardHacking

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The set `X` of occupancy vectors **contains a relatively open piece** of the affine
subspace `L`: some open set `O` of `V` meets `L`, and every point of `L` inside `O` is in `X`.
For an MDP, `L` is the affine hull of all occupancy vectors, and `X = F '' Π̂`. -/
def ContainsRelativelyOpen (L : AffineSubspace ℝ V) (X : Set V) : Prop :=
  ∃ O : Set V, IsOpen O ∧ (∃ x₀, x₀ ∈ O ∧ x₀ ∈ L) ∧ ∀ x ∈ O, x ∈ L → x ∈ X

/-- Walking from a point `x₀` of an open set `O` a little in a direction `v` of `L` stays
inside `O` and inside `L`. -/
theorem exists_scale_mem {L : AffineSubspace ℝ V} {O : Set V} (hO : IsOpen O) {x₀ : V}
    (hx₀O : x₀ ∈ O) (hx₀L : x₀ ∈ L) {v : V} (hv : v ∈ L.direction) :
    ∃ ε : ℝ, 0 < ε ∧ x₀ + ε • v ∈ O ∧ x₀ + ε • v ∈ L := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO x₀ hx₀O
  have hpos : 0 < 2 * (‖v‖ + 1) := by positivity
  refine ⟨r / (2 * (‖v‖ + 1)), by positivity, hball ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), div_mul_eq_mul_div, div_lt_iff₀ hpos]
    nlinarith [norm_nonneg v]
  · rw [add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction (L.direction.smul_mem _ hv) hx₀L

variable {L : AffineSubspace ℝ V} {X : Set V}

/-- Along any direction of `L`, the occupancy set contains a short segment from the base point
`x₀` of the open piece. -/
theorem ContainsRelativelyOpen.exists_segment (h : ContainsRelativelyOpen L X) :
    ∃ x₀ ∈ X, x₀ ∈ L ∧ ∀ v ∈ L.direction, ∃ ε : ℝ, 0 < ε ∧ x₀ + ε • v ∈ X := by
  obtain ⟨O, hO, ⟨x₀, hx₀O, hx₀L⟩, hsub⟩ := h
  refine ⟨x₀, hsub x₀ hx₀O hx₀L, hx₀L, fun v hv => ?_⟩
  obtain ⟨ε, hε, hO', hL'⟩ := exists_scale_mem hO hx₀O hx₀L hv
  exact ⟨ε, hε, hsub _ hO' hL'⟩

/-- One step of the proof of Theorem 1. If `ℓ₁ v > 0` along a direction `v` of `L`, then
unhackability forces `ℓ₂ v ≥ 0`. Otherwise a short step from `x₀` along `v` raises `ℓ₁` and
lowers `ℓ₂`. -/
theorem nonneg_of_pos {ℓ₁ ℓ₂ : V →ₗ[ℝ] ℝ} (h : Unhackable (fun x => ℓ₁ x) (fun x => ℓ₂ x) X)
    (hopen : ContainsRelativelyOpen L X) {v : V} (hv : v ∈ L.direction) (h₁ : 0 < ℓ₁ v) :
    0 ≤ ℓ₂ v := by
  obtain ⟨x₀, hx₀, -, hseg⟩ := hopen.exists_segment
  obtain ⟨ε, hε, hp⟩ := hseg v hv
  by_contra hneg
  refine h ⟨x₀, hx₀, x₀ + ε • v, hp, ?_, ?_⟩ <;> simp only [map_add, map_smul, smul_eq_mul]
  · nlinarith
  · nlinarith [not_le.1 hneg]

/-- Symmetric step: `ℓ₁ v < 0` forces `ℓ₂ v ≤ 0`. -/
theorem nonpos_of_neg {ℓ₁ ℓ₂ : V →ₗ[ℝ] ℝ} (h : Unhackable (fun x => ℓ₁ x) (fun x => ℓ₂ x) X)
    (hopen : ContainsRelativelyOpen L X) {v : V} (hv : v ∈ L.direction) (h₁ : ℓ₁ v < 0) :
    ℓ₂ v ≤ 0 := by
  have := nonneg_of_pos h hopen (L.direction.neg_mem hv) (by simpa using h₁)
  simpa using this

/-- If `ℓ` is not constant on `X ⊆ L`, there is a direction `w` of `L` with `ℓ w > 0`. -/
theorem exists_pos_direction {ℓ : V →ₗ[ℝ] ℝ} (hX : X ⊆ L) (ht : ¬ Trivial (fun x => ℓ x) X) :
    ∃ w ∈ L.direction, 0 < ℓ w := by
  simp only [Trivial, not_forall] at ht
  obtain ⟨x, hx, y, hy, hne⟩ := ht
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨y -ᵥ x, AffineSubspace.vsub_mem_direction (hX hy) (hX hx), by simp [hlt]⟩
  · exact ⟨x -ᵥ y, AffineSubspace.vsub_mem_direction (hX hx) (hX hy), by simp [hgt]⟩

/-- Ties are shared: a direction of `L` along which `ℓ₁` is flat is flat for `ℓ₂` too. We use
a direction `w` with `ℓ₁ w > 0` to tilt `v` slightly so that it has a strict sign. -/
theorem eq_zero_of_eq_zero {ℓ₁ ℓ₂ : V →ₗ[ℝ] ℝ}
    (h : Unhackable (fun x => ℓ₁ x) (fun x => ℓ₂ x) X)
    (hopen : ContainsRelativelyOpen L X) {w : V} (hw : w ∈ L.direction) (hw₁ : 0 < ℓ₁ w)
    {v : V} (hv : v ∈ L.direction) (h₁ : ℓ₁ v = 0) : ℓ₂ v = 0 := by
  have key : ∀ u ∈ L.direction, ℓ₁ u = 0 → 0 < ℓ₂ u → False := by
    intro u hu hu₁ hu₂
    set δ : ℝ := ℓ₂ u / (2 * (|ℓ₂ w| + 1)) with hδ
    have hδpos : 0 < δ := by positivity
    have hneg : ℓ₁ (u - δ • w) < 0 := by
      simp only [map_sub, map_smul, smul_eq_mul, sub_neg, hu₁]; positivity
    have := nonpos_of_neg h hopen (L.direction.sub_mem hu (L.direction.smul_mem δ hw)) hneg
    have habs : δ * ℓ₂ w ≤ δ * |ℓ₂ w| := mul_le_mul_of_nonneg_left (le_abs_self _) hδpos.le
    have hlt : δ * |ℓ₂ w| < ℓ₂ u := by
      rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg (ℓ₂ w)]
    simp only [map_sub, map_smul, smul_eq_mul] at this
    linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact key (-v) (L.direction.neg_mem hv) (by simp [h₁]) (by simpa using hlt)
  · exact key v hv h₁ hgt

/-- **Theorem 1, strong form.** Let the occupancy set `X ⊆ L` contain a relatively open piece of
`L`. If `ℓ₁` and `ℓ₂` are unhackable and neither is constant on `X`, there is `c > 0` with
`ℓ₂ x - ℓ₂ y = c (ℓ₁ x - ℓ₁ y)` for all `x, y ∈ X`. So `ℓ₂` is an increasing affine function
of `ℓ₁` on `X`. -/
theorem unhackable_nontrivial_affine {ℓ₁ ℓ₂ : V →ₗ[ℝ] ℝ} (hX : X ⊆ L)
    (hopen : ContainsRelativelyOpen L X) (h : Unhackable (fun x => ℓ₁ x) (fun x => ℓ₂ x) X)
    (t₁ : ¬ Trivial (fun x => ℓ₁ x) X) (t₂ : ¬ Trivial (fun x => ℓ₂ x) X) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ X, ∀ y ∈ X, ℓ₂ x - ℓ₂ y = c * (ℓ₁ x - ℓ₁ y) := by
  obtain ⟨w, hw, hw₁⟩ := exists_pos_direction hX t₁
  have hprop : ∀ v ∈ L.direction, ℓ₂ v = (ℓ₂ w / ℓ₁ w) * ℓ₁ v := by
    intro v hv
    set u := v - (ℓ₁ v / ℓ₁ w) • w with hu
    have hu₁ : ℓ₁ u = 0 := by simp [hu, hw₁.ne']
    have hu₂ := eq_zero_of_eq_zero h hopen hw hw₁
      (L.direction.sub_mem hv (L.direction.smul_mem _ hw)) hu₁
    simp only [map_sub, map_smul, smul_eq_mul] at hu₂
    rw [sub_eq_zero.1 hu₂]
    ring
  have hc₀ : 0 ≤ ℓ₂ w / ℓ₁ w := div_nonneg (nonneg_of_pos h hopen hw hw₁) hw₁.le
  have hsub : ∀ x ∈ X, ∀ y ∈ X, ℓ₂ x - ℓ₂ y = (ℓ₂ w / ℓ₁ w) * (ℓ₁ x - ℓ₁ y) := by
    intro x hx y hy
    have := hprop (x -ᵥ y) (AffineSubspace.vsub_mem_direction (hX hx) (hX hy))
    simpa using this
  refine ⟨ℓ₂ w / ℓ₁ w, hc₀.lt_of_ne ?_, hsub⟩
  intro hc
  apply t₂
  intro x hx y hy
  have := hsub x hx y hy
  rw [← hc] at this
  linarith

/-- **Theorem 1** (Skalse et al. 2022), with Corollaries 1 and 2 as special cases of the
hypothesis. If the occupancy set of a policy set contains a relatively open piece of the
affine hull, then any two rewards that are unhackable and non-trivial on it are equivalent. -/
theorem unhackable_nontrivial_equivalent {ℓ₁ ℓ₂ : V →ₗ[ℝ] ℝ} (hX : X ⊆ L)
    (hopen : ContainsRelativelyOpen L X) (h : Unhackable (fun x => ℓ₁ x) (fun x => ℓ₂ x) X)
    (t₁ : ¬ Trivial (fun x => ℓ₁ x) X) (t₂ : ¬ Trivial (fun x => ℓ₂ x) X) :
    Equivalent (fun x => ℓ₁ x) (fun x => ℓ₂ x) X := by
  obtain ⟨c, hc, hxy⟩ := unhackable_nontrivial_affine hX hopen h t₁ t₂
  intro x hx y hy
  have := hxy x hx y hy
  constructor <;> intro hle <;> nlinarith

end RewardHacking
