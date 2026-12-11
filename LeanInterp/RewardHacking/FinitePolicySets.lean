import LeanInterp.RewardHacking.Hackability
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Finite policy sets (Skalse et al. 2022, Theorem 2, Corollary 3)

On a finite set of policies, unhackable pairs of rewards that are not equivalent do exist.
Skalse et al. argue by rotating `R₁` toward `-R₁` until the first strict inequality of `R₁`
becomes a tie.

We prove the statement in occupancy space, for a finite set `X` of occupancy vectors in a real
vector space `V`, with rewards the linear functions `ℓ : V →ₗ[ℝ] ℝ`.

**A correction to the printed statement.** The paper assumes only that the policy set has two
policies with different occupancy vectors. That is too weak. With exactly two policies, a
non-trivial `R₂` that is unhackable with `R₁` must order the two policies as `R₁` does, so it
is equivalent to `R₁`. The paper's dimension count, "the trivial rewards form a subspace of
dimension at most `|S||A| - 2`", is off by one: the rewards that are trivial on `X` form a
subspace of codimension `dim(affine hull of X)`, which is one for two points. The correct
hypothesis is that `X` has three affinely independent points, that is, `X` is **not
collinear**. We prove the theorem under `¬ Collinear ℝ X`, and `two_policies_counterexample`
and `printed_theorem2_fails_in_mdp` (in `SkalseSanity.lean`) prove that two policies do not
suffice, the second inside a finite MDP that meets every printed hypothesis.

Our proof avoids paths. We pick a reward `g` that is zero on the direction where `ℓ₁` is flat
inside the affine hull, and tilt `ℓ₁` along it. Each pair of points that `ℓ₁` separates has a
first tilt at which it becomes a tie. We take the earliest of these finitely many tilts.

Main declarations:

* `exists_reversal`: the reward `ℓ₂` at the first tie, with its three properties.
* `exists_unhackable_not_equivalent`: **Theorem 2**, corrected.
* `exists_simplification`: **Corollary 3**, corrected: a non-trivial simplification exists when
  `ℓ₁` separates all points of `X`.
-/

namespace RewardHacking

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Rewards that are not trivial on `X` and that never reverse a strict inequality of `ℓ₁` but
turn one into a tie. The earliest tie along a tilt of `ℓ₁`. -/
theorem exists_reversal {X : Set V} (hfin : X.Finite) (hcol : ¬ Collinear ℝ X)
    {ℓ₁ : V →ₗ[ℝ] ℝ} (hnt : ¬ Trivial (fun x => ℓ₁ x) X) :
    ∃ ℓ₂ : V →ₗ[ℝ] ℝ, ¬ Trivial (fun x => ℓ₂ x) X ∧
      (∀ x ∈ X, ∀ y ∈ X, ℓ₁ x < ℓ₁ y → ℓ₂ x ≤ ℓ₂ y) ∧
      ∃ x ∈ X, ∃ y ∈ X, ℓ₁ x < ℓ₁ y ∧ ℓ₂ x = ℓ₂ y := by
  -- two points separated by `ℓ₁`
  obtain ⟨x₁, hx₁, x₂, hx₂, hlt⟩ : ∃ x₁ ∈ X, ∃ x₂ ∈ X, ℓ₁ x₁ < ℓ₁ x₂ := by
    simp only [Trivial, not_forall] at hnt
    obtain ⟨x, hx, y, hy, hne⟩ := hnt
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨x, hx, y, hy, h⟩
    · exact ⟨y, hy, x, hx, h⟩
  set d₀ := x₂ - x₁ with hd₀
  have ha₀ : 0 < ℓ₁ d₀ := by simp [hd₀]; linarith
  -- a third point off the line through `x₁` and `x₂`
  obtain ⟨x₃, hx₃, hoff⟩ : ∃ x₃ ∈ X, ∀ r : ℝ, x₃ ≠ r • d₀ + x₁ := by
    rw [collinear_iff_of_mem hx₁] at hcol
    push Not at hcol
    simpa using hcol d₀
  set e := x₃ - x₁ with he
  set w := e - (ℓ₁ e / ℓ₁ d₀) • d₀ with hw
  have hw₁ : ℓ₁ w = 0 := by simp [hw]; field_simp; ring
  have hw₀ : w ≠ 0 := by
    intro h0
    refine hoff (ℓ₁ e / ℓ₁ d₀) ?_
    have : e = (ℓ₁ e / ℓ₁ d₀) • d₀ := sub_eq_zero.1 h0
    rw [← this, he]; abel
  -- a reward `g` with `g w = 1`, bent so that `g d₀ < 0`
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℝ V, φ w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hw₀ ((Module.forall_dual_apply_eq_zero_iff ℝ w).1 hcon)
  set g : V →ₗ[ℝ] ℝ := (φ w)⁻¹ • φ with hg
  have hgw : g w = 1 := by simp [hg, hφ]
  set μ : ℝ := -(|g d₀| + 1) / ℓ₁ d₀ with hμ
  set g' : V →ₗ[ℝ] ℝ := g + μ • ℓ₁ with hg'
  have hg'w : g' w = 1 := by simp [hg', hgw, hw₁]
  have hg'd : g' d₀ < 0 := by
    have : μ * ℓ₁ d₀ = -(|g d₀| + 1) := by rw [hμ]; field_simp
    simp only [hg', LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    nlinarith [le_abs_self (g d₀)]
  -- the finite set of pairs that `ℓ₁` separates and `g'` pulls the other way
  classical
  let P : Finset (V × V) := (hfin.toFinset ×ˢ hfin.toFinset).filter
    fun p => ℓ₁ p.1 < ℓ₁ p.2 ∧ g' (p.2 - p.1) < 0
  have hPne : P.Nonempty := ⟨(x₁, x₂), by
    simp only [P, Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset]
    exact ⟨⟨hx₁, hx₂⟩, hlt, hg'd⟩⟩
  let root : V × V → ℝ := fun p => (ℓ₁ p.2 - ℓ₁ p.1) / -(g' (p.2 - p.1))
  obtain ⟨p, hpP, hpmin⟩ := Finset.exists_min_image P root hPne
  simp only [P, Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset] at hpP
  obtain ⟨⟨hp₁, hp₂⟩, hpa, hpb⟩ := hpP
  have hroot_pos : 0 < root p := div_pos (by linarith) (by linarith)
  refine ⟨ℓ₁ + root p • g', ?_, ?_, p.1, hp₁, p.2, hp₂, hpa, ?_⟩
  · intro htriv
    have h1 := htriv x₂ hx₂ x₁ hx₁
    have h2 := htriv x₃ hx₃ x₁ hx₁
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h1 h2
    have hd : (ℓ₁ + root p • g') d₀ = 0 := by
      simp only [hd₀, map_sub, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; linarith
    have hee : (ℓ₁ + root p • g') e = 0 := by
      simp only [he, map_sub, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; linarith
    have : (ℓ₁ + root p • g') w = 0 := by
      simp only [hw, map_sub, map_smul, hd, hee, smul_zero, sub_zero]
    simp only [LinearMap.add_apply, hw₁, LinearMap.smul_apply, hg'w, smul_eq_mul, mul_one,
      zero_add] at this
    exact hroot_pos.ne' this
  · intro x hx y hy hxy
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases hb : g' (y - x) < 0
    · have hmem : (x, y) ∈ P := by
        simp only [P, Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset]
        exact ⟨⟨hx, hy⟩, hxy, hb⟩
      have hle := hpmin (x, y) hmem
      have hle' : root p * -(g' (y - x)) ≤ ℓ₁ y - ℓ₁ x :=
        (le_div_iff₀ (neg_pos.2 hb)).1 hle
      have hgy : g' y - g' x = g' (y - x) := by simp
      nlinarith
    · have : 0 ≤ g' y - g' x := by
        have : 0 ≤ g' (y - x) := not_lt.1 hb
        simpa using this
      nlinarith [mul_nonneg hroot_pos.le this]
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    have hne : -(g' (p.2 - p.1)) ≠ 0 := by linarith
    have : root p * -(g' (p.2 - p.1)) = ℓ₁ p.2 - ℓ₁ p.1 := by
      simp only [root]; field_simp; exact div_self hpb.ne
    have hgy : g' p.2 - g' p.1 = g' (p.2 - p.1) := by simp
    nlinarith

/-- A set that is not collinear has two different points. -/
theorem exists_ne_of_not_collinear {X : Set V} (hcol : ¬ Collinear ℝ X) :
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y := by
  by_contra hcon
  push Not at hcon
  have hsub : X.Subsingleton := fun x hx y hy => hcon x hx y hy
  rcases hsub.eq_empty_or_singleton with rfl | ⟨a, rfl⟩
  · exact hcol (collinear_empty ℝ V)
  · exact hcol (collinear_singleton ℝ a)

/-- Two different points are separated by some linear reward: `ℓ x < ℓ y`. -/
theorem exists_lt_of_ne {x y : V} (hne : x ≠ y) : ∃ ℓ : V →ₗ[ℝ] ℝ, ℓ x < ℓ y := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℝ V, φ (y - x) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact sub_ne_zero.2 hne.symm ((Module.forall_dual_apply_eq_zero_iff ℝ (y - x)).1 hcon)
  rcases lt_or_gt_of_ne hφ with h | h
  · exact ⟨-φ, by simp at h ⊢; linarith⟩
  · exact ⟨φ, by simp at h; linarith⟩

/-- **Theorem 2** (Skalse et al. 2022), with the hypothesis corrected to "not collinear".
For any finite occupancy set `X` that is not contained in a line, and any reward `ℓ₁`, there is
a non-trivial reward `ℓ₂` that is unhackable with `ℓ₁` but not equivalent to it.

The printed statement asks only for two policies with different occupancy vectors. That is
false for two policies: see `two_policies_counterexample`. -/
theorem exists_unhackable_not_equivalent {X : Set V} (hfin : X.Finite)
    (hcol : ¬ Collinear ℝ X) (ℓ₁ : V →ₗ[ℝ] ℝ) :
    ∃ ℓ₂ : V →ₗ[ℝ] ℝ, ¬ Trivial (fun x => ℓ₂ x) X ∧
      Unhackable (fun x => ℓ₁ x) (fun x => ℓ₂ x) X ∧
      ¬ Equivalent (fun x => ℓ₁ x) (fun x => ℓ₂ x) X := by
  by_cases hnt : Trivial (fun x => ℓ₁ x) X
  · obtain ⟨x, hx, y, hy, hne⟩ := exists_ne_of_not_collinear hcol
    obtain ⟨ℓ₂, hℓ⟩ := exists_lt_of_ne hne
    refine ⟨ℓ₂, fun ht => hℓ.ne (ht x hx y hy), unhackable_of_trivial hnt, fun heq => ?_⟩
    exact absurd (heq y hy x hx |>.1 (hnt y hy x hx).le) (not_le.2 hℓ)
  · obtain ⟨ℓ₂, ht, hle, x, hx, y, hy, hlt, he⟩ := exists_reversal hfin hcol hnt
    refine ⟨ℓ₂, ht, ?_, fun heq => ?_⟩
    · rintro ⟨a, ha, b, hb, h₁, h₂⟩
      exact absurd (hle a ha b hb h₁) (not_le.2 h₂)
    · exact absurd ((heq y hy x hx).2 he.ge) (not_le.2 hlt)

/-- **Corollary 3** (Skalse et al. 2022), with the hypothesis corrected to "not collinear".
If `ℓ₁` gives different values to different points of a finite occupancy set that is not
contained in a line, `ℓ₁` has a non-trivial simplification. -/
theorem exists_simplification {X : Set V} (hfin : X.Finite) (hcol : ¬ Collinear ℝ X)
    {ℓ₁ : V →ₗ[ℝ] ℝ} (hinj : ∀ x ∈ X, ∀ y ∈ X, ℓ₁ x = ℓ₁ y → x = y) :
    ∃ ℓ₂ : V →ₗ[ℝ] ℝ, ¬ Trivial (fun x => ℓ₂ x) X ∧
      IsSimplification (fun x => ℓ₂ x) (fun x => ℓ₁ x) X := by
  have hnt : ¬ Trivial (fun x => ℓ₁ x) X := by
    obtain ⟨x, hx, y, hy, hne⟩ := exists_ne_of_not_collinear hcol
    exact fun ht => hne (hinj x hx y hy (ht x hx y hy))
  obtain ⟨ℓ₂, ht, hle, x, hx, y, hy, hlt, he⟩ := exists_reversal hfin hcol hnt
  refine ⟨ℓ₂, ht, hle, fun a ha b hb hab => ?_, x, hx, y, hy, he, hlt.ne⟩
  rw [hinj a ha b hb hab]

end RewardHacking
