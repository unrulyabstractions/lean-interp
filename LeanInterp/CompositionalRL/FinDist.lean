import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.Ring

/-!
# Finitely supported probability distributions

Bakirtzis, Savvas and Topcu (arXiv 2208.13687, Definition 1) let the transition of an MDP be a
probability measure on the state space. They say that, "for simplicity, we take everything to be
discrete". We take the discrete case in the form that needs no finiteness of the state space: a
**finitely supported distribution** on `S` is a function `S → ℝ` that is nonnegative, is zero
outside a finite set and adds up to `1`.

This is the paper's `P_S` in the discrete case. It has the two operations the paper uses.

* The **pushforward** `μ.map f` of `μ` along `f : S → T` (Definition 34 of the paper, written
  `f_*μ`). It gives each `t` the total mass of the points that `f` sends to `t`.
* The **expectation** `μ.expect v = ∑ₛ μ(s) v(s)` of a function `v : S → ℝ`.

Main declarations:

* `FinDist`, `FinDist.map`, `FinDist.map_id`, `FinDist.map_comp`: the pushforward is a functor.
* `FinDist.map_apply`: `(f_*μ)(t) = ∑_{f s = t} μ(s)`.
* `FinDist.expect_map`: the change of variables `E_{f_*μ}[v] = E_μ[v ∘ f]`.
* `FinDist.point`: the point mass `δ_s`.
-/

open Finsupp Finset

namespace LeanInterp.CompositionalRL

/-- A **finitely supported probability distribution** on `S`: nonnegative weights, finitely many
of them nonzero, adding up to `1`. In the paper this is an element of `P_S` in the discrete
case. -/
structure FinDist (S : Type*) where
  /-- The weights, as a finitely supported function. -/
  weight : S →₀ ℝ
  /-- Every weight is nonnegative. -/
  nonneg : ∀ s, 0 ≤ weight s
  /-- The weights add up to `1`. -/
  total : weight.sum (fun _ p => p) = 1

namespace FinDist

variable {S T U : Type*}

/-- A distribution is read as its weight function. -/
instance : CoeFun (FinDist S) (fun _ => S → ℝ) := ⟨fun μ => μ.weight⟩

/-- Two distributions are equal when all their weights are. -/
@[ext] theorem ext {μ ν : FinDist S} (h : ∀ s, μ s = ν s) : μ = ν := by
  cases μ with | mk μ _ _ => cases ν with | mk ν _ _ =>
  have : μ = ν := Finsupp.ext h
  subst this
  rfl

/-- **The point mass** `δ_s`: the distribution that puts all weight on `s`. -/
noncomputable def point (s : S) : FinDist S where
  weight := Finsupp.single s 1
  nonneg t := by
    classical
    rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  total := by simp

/-- The pushforward of a nonnegative finitely supported function has the expected weight at
each point: the total mass of the preimage. -/
theorem mapDomain_apply_eq_sum [DecidableEq T] (f : S → T) (w : S →₀ ℝ) (t : T) :
    Finsupp.mapDomain f w t = ∑ s ∈ w.support with f s = t, w s := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : f s = t
  · subst h; simp
  · simp [Finsupp.single_eq_of_ne' h, h]

/-- **A distribution on a finite type**, from its weights. -/
noncomputable def ofFintype [Fintype S] (p : S → ℝ) (h0 : ∀ s, 0 ≤ p s) (h1 : ∑ s, p s = 1) :
    FinDist S where
  weight := Finsupp.equivFunOnFinite.symm p
  nonneg := h0
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact h1

/-- The weights of `ofFintype` are the given function. -/
@[simp] theorem ofFintype_apply [Fintype S] (p : S → ℝ) (h0 : ∀ s, 0 ≤ p s) (h1 : ∑ s, p s = 1)
    (s : S) : ofFintype p h0 h1 s = p s := rfl

/-- The pushforward weight can be summed over any finite set that contains the support. -/
theorem mapDomain_apply_of_support_subset [DecidableEq T] (f : S → T) (w : S →₀ ℝ) (U : Finset S)
    (hU : w.support ⊆ U) (t : T) :
    Finsupp.mapDomain f w t = ∑ s ∈ U with f s = t, w s := by
  rw [mapDomain_apply_eq_sum]
  refine Finset.sum_subset (Finset.filter_subset_filter _ hU) fun p hp hnp => ?_
  have hpU := Finset.mem_filter.1 hp
  by_contra hne
  exact hnp (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hne, hpU.2⟩)

/-- **The pushforward** `f_*μ` of a distribution along `f : S → T` (Definition 34 of the
paper). The chance of `t` is the total chance of the points that `f` sends to `t`. -/
noncomputable def map (f : S → T) (μ : FinDist S) : FinDist T where
  weight := Finsupp.mapDomain f μ.weight
  nonneg t := by
    classical
    rw [mapDomain_apply_eq_sum]
    exact Finset.sum_nonneg fun s _ => μ.nonneg s
  total := by
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact μ.total

/-- On a finite type, `(f_*μ)(t)` sums over all of the type. -/
theorem map_apply_fintype [Fintype S] [DecidableEq T] (f : S → T) (μ : FinDist S) (t : T) :
    μ.map f t = ∑ s with f s = t, μ s :=
  mapDomain_apply_of_support_subset f μ.weight Finset.univ (fun _ _ => Finset.mem_univ _) t

/-- `(f_*μ)(t) = ∑_{f s = t} μ(s)`. -/
theorem map_apply [DecidableEq T] (f : S → T) (μ : FinDist S) (t : T) :
    μ.map f t = ∑ s ∈ μ.weight.support with f s = t, μ s := by
  exact mapDomain_apply_eq_sum f μ.weight t

/-- The pushforward along the identity changes nothing. -/
theorem map_id (μ : FinDist S) : μ.map id = μ := by
  ext s
  change Finsupp.mapDomain id μ.weight s = μ.weight s
  rw [Finsupp.mapDomain_id]

/-- An injective map has an injective pushforward. -/
theorem map_injective_of_injective {f : S → T} (hf : Function.Injective f) :
    Function.Injective (map (S := S) f) := by
  intro μ ν h
  ext s
  have := congrArg (fun κ : FinDist T => κ (f s)) h
  simpa [map, Finsupp.mapDomain_apply_of_injective hf] using this

/-- Two distributions that live on a set where `f` is injective, and have the same pushforward
along `f`, are equal. -/
theorem eq_of_map_eq_of_injOn {f : S → T} {A : Set S} (hf : Set.InjOn f A) {μ ν : FinDist S}
    (hμ : ∀ p, μ p ≠ 0 → p ∈ A) (hν : ∀ p, ν p ≠ 0 → p ∈ A) (h : μ.map f = ν.map f) :
    μ = ν := by
  ext p
  by_cases hp : p ∈ A
  · have e1 := Finsupp.mapDomain_apply' A μ.weight (fun q hq => hμ q (Finsupp.mem_support_iff.1 hq))
      hf hp
    have e2 := Finsupp.mapDomain_apply' A ν.weight (fun q hq => hν q (Finsupp.mem_support_iff.1 hq))
      hf hp
    have := congrArg (fun κ : FinDist T => κ (f p)) h
    simp only [map] at this
    change Finsupp.mapDomain f μ.weight (f p) = Finsupp.mapDomain f ν.weight (f p) at this
    rw [e1, e2] at this
    exact this
  · have h1 : μ p = 0 := by_contra fun hne => hp (hμ p hne)
    have h2 : ν p = 0 := by_contra fun hne => hp (hν p hne)
    rw [h1, h2]

/-- The pushforward is functorial: `(g ∘ f)_* = g_* ∘ f_*`. -/
theorem map_comp (f : S → T) (g : T → U) (μ : FinDist S) :
    μ.map (g ∘ f) = (μ.map f).map g := by
  ext u
  change Finsupp.mapDomain (g ∘ f) μ.weight u = Finsupp.mapDomain g (Finsupp.mapDomain f μ.weight) u
  rw [Finsupp.mapDomain_comp]

/-- A pushforward of a point mass is the point mass at the image. -/
theorem map_point (f : S → T) (s : S) : (point s).map f = point (f s) := by
  ext t
  change Finsupp.mapDomain f (Finsupp.single s 1) t = Finsupp.single (f s) 1 t
  rw [Finsupp.mapDomain_single]

/-- **Restriction along an injection.** If `f : T → S` is injective and `μ` puts weight only on
the range of `f`, then `μ` is the pushforward of a distribution on `T`. We call it `comap`. -/
noncomputable def comap (f : T → S) (hf : Function.Injective f) (μ : FinDist S)
    (h : ∀ s, μ s ≠ 0 → s ∈ Set.range f) : FinDist T where
  weight := Finsupp.comapDomain f μ.weight hf.injOn
  nonneg t := by
    rw [Finsupp.comapDomain_apply]
    exact μ.nonneg (f t)
  total := by
    have hsupp : (↑μ.weight.support : Set S) ⊆ Set.range f := fun s hs =>
      h s (Finsupp.mem_support_iff.1 hs)
    have hmap := Finsupp.mapDomain_comapDomain f hf μ.weight hsupp
    have hsum := Finsupp.sum_mapDomain_index
      (f := f) (s := Finsupp.comapDomain f μ.weight hf.injOn) (h := fun _ p => p)
      (fun _ => rfl) (fun _ _ _ => rfl)
    rw [hmap] at hsum
    rw [← hsum]
    exact μ.total

/-- The pushforward of `comap` along `f` recovers the distribution. -/
theorem map_comap (f : T → S) (hf : Function.Injective f) (μ : FinDist S)
    (h : ∀ s, μ s ≠ 0 → s ∈ Set.range f) : (μ.comap f hf h).map f = μ := by
  ext s
  have hsupp : (↑μ.weight.support : Set S) ⊆ Set.range f := fun s hs =>
    h s (Finsupp.mem_support_iff.1 hs)
  change Finsupp.mapDomain f (Finsupp.comapDomain f μ.weight hf.injOn) s = μ.weight s
  rw [Finsupp.mapDomain_comapDomain f hf μ.weight hsupp]

/-- On a one-point space there is only one distribution. -/
theorem eq_point_of_subsingleton [Subsingleton S] (μ : FinDist S) (s : S) : μ = point s := by
  ext t
  obtain rfl : t = s := Subsingleton.elim t s
  have h : μ.weight.sum (fun _ p => p) = μ t :=
    Finsupp.sum_eq_single t (fun b _ hb => absurd (Subsingleton.elim b t) hb) (fun _ => rfl)
  rw [μ.total] at h
  change μ.weight t = Finsupp.single t 1 t
  rw [Finsupp.single_eq_same]
  exact h.symm

/-- **The expectation** `E_μ[v] = ∑ₛ μ(s) v(s)`. -/
noncomputable def expect (μ : FinDist S) (v : S → ℝ) : ℝ :=
  μ.weight.sum fun s p => p * v s

/-- **On a finite type** the expectation is the finite sum `∑ₛ μ(s) v(s)`. -/
theorem expect_fintype [Fintype S] (μ : FinDist S) (v : S → ℝ) :
    μ.expect v = ∑ s, μ s * v s := by
  unfold expect
  exact Finsupp.sum_fintype _ _ (fun _ => zero_mul _)

/-- **Change of variables.** `E_{f_*μ}[v] = E_μ[v ∘ f]`. -/
theorem expect_map (f : S → T) (μ : FinDist S) (v : T → ℝ) :
    (μ.map f).expect v = μ.expect (v ∘ f) := by
  unfold expect map
  exact Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

/-- The expectation of a point mass is the value at the point. -/
theorem expect_point (s : S) (v : S → ℝ) : (point s).expect v = v s := by
  unfold expect point
  rw [Finsupp.sum_single_index (zero_mul _)]
  simp

/-- The expectation of a constant is the constant. -/
theorem expect_const (μ : FinDist S) (c : ℝ) : μ.expect (fun _ => c) = c := by
  unfold expect
  have : (μ.weight.sum fun s p => p * c) = (μ.weight.sum fun _ p => p) * c := by
    simp only [Finsupp.sum, Finset.sum_mul]
  rw [this, μ.total, one_mul]

/-- The expectation is monotone. -/
theorem expect_mono (μ : FinDist S) {v w : S → ℝ} (h : ∀ s, v s ≤ w s) :
    μ.expect v ≤ μ.expect w :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (μ.nonneg s)

/-- The expectation is additive. -/
theorem expect_add (μ : FinDist S) (v w : S → ℝ) :
    μ.expect (fun s => v s + w s) = μ.expect v + μ.expect w := by
  unfold expect
  simp only [mul_add, Finsupp.sum, Finset.sum_add_distrib]

/-- Constants come out of the expectation. -/
theorem expect_const_mul (μ : FinDist S) (c : ℝ) (v : S → ℝ) :
    μ.expect (fun s => c * v s) = c * μ.expect v := by
  unfold expect
  simp only [Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- A bound on `v` bounds its expectation. -/
theorem abs_expect_le (μ : FinDist S) {v : S → ℝ} {B : ℝ} (h : ∀ s, |v s| ≤ B) :
    |μ.expect v| ≤ B := by
  have hup : μ.expect v ≤ B := by
    simpa [expect_const] using μ.expect_mono (w := fun _ => B) fun s => (abs_le.1 (h s)).2
  have hlo : -B ≤ μ.expect v := by
    have := μ.expect_mono (v := fun _ => -B) fun s => (abs_le.1 (h s)).1
    simpa [expect_const] using this
  exact abs_le.2 ⟨hlo, hup⟩

/-- The expectation is linear in the difference of two functions. -/
theorem expect_sub (μ : FinDist S) (v w : S → ℝ) :
    μ.expect (fun s => v s - w s) = μ.expect v - μ.expect w := by
  unfold expect
  simp only [mul_sub, Finsupp.sum, Finset.sum_sub_distrib]

/-- Functions that agree on the support have the same expectation. -/
theorem expect_congr (μ : FinDist S) {v w : S → ℝ} (h : ∀ s, μ s ≠ 0 → v s = w s) :
    μ.expect v = μ.expect w := by
  unfold expect
  refine Finset.sum_congr rfl fun s hs => ?_
  change μ.weight s * v s = μ.weight s * w s
  rw [h s (Finsupp.mem_support_iff.1 hs)]

end FinDist

end LeanInterp.CompositionalRL
