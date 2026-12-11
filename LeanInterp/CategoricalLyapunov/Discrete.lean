import LeanInterp.CategoricalLyapunov.TypeSetting

/-!
# Discrete-time stability

Ames, Moeller, Tabuada, *Categorical Lyapunov Theory I: Stability of Flows*
(arXiv 2502.15276), Section 4.2 (Lemma 5, Proposition 2).

A map `F : E → E` on a metric space gives the flow `ϕ(k, x) = Fᵏ(x)` of the monoid `ℕ`. The
categorical notions then say the following.

* `F x* = x*` is an equilibrium.
* Stability: one order isomorphism `α` of `ℝ≥0` with `‖Fᵏ x‖ ≤ α(‖x‖)` for all `k` and `x`.
* A Lyapunov morphism is a function `V : E → ℝ≥0` squeezed between `α(‖x‖)` and `ᾱ(‖x‖)`
  with `V (F x) ≤ V x`. This is the textbook condition `∇V ≤ 0`.

`discreteStable_iff_exists_lyapunov` is Proposition 2 with the squeeze condition that Paper I's
Definition 8 uses. `eps_delta_of_stable` is Lemma 5. Plain positivity (`V ≥ 0`, `V = 0` only
at `x*`) is not enough; see `Errata.lean`.

Main declarations:

* `discreteFlow`: the flow of `F`.
* `DiscreteStable`, `DiscreteLyapunov`: the pointwise form of stability and of Lyapunov morphisms.
* `discrete_isStable_iff`, `discrete_lyapunov_iff`: categorical and pointwise agree.
* `eps_delta_of_stable`: Lemma 5.
* `discreteStable_iff_exists_lyapunov`: Proposition 2.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory NNReal

namespace LeanInterp.CategoricalLyapunov

namespace TypeSetting

attribute [local simp] types_tensorObj_def types_tensorUnit_def

variable {E : Type} [MetricSpace E]

/-- The time monoid `ℕ` of discrete time, as a monoid object of `Type`. -/
instance natMonObj : MonObj (ℕ : Type) := timeMonObj ℕ

/-- The flow `ϕ(k, x) = Fᵏ(x)` of a map `F : E → E` (Paper I, Section 4.2). -/
def discreteFlow (F : E → E) : Flow (ℕ : Type) E :=
  flowOfAction ℕ E (fun k x => F^[k] x) (fun _ => rfl)
    (fun s t x => by
      change F^[s + t] x = F^[s] (F^[t] x)
      rw [Function.iterate_add_apply])

/-- Stability in the pointwise form: `x*` is a fixed point, and one order isomorphism `α` of `ℝ≥0`
bounds `‖Fᵏ x‖ ≤ α(‖x‖)` for all `k` and `x`. -/
def DiscreteStable (F : E → E) (x : E) : Prop :=
  F x = x ∧ ∃ α : ℝ≥0 ≃o ℝ≥0, ∀ k y, nnDist (F^[k] y) x ≤ α (nnDist y x)

/-- A pointwise Lyapunov function for `F` at `x*`: squeezed between `α(‖y‖)` and `ᾱ(‖y‖)` for
two order isomorphisms of `ℝ≥0`, and not increasing along `F`. -/
def DiscreteLyapunov (F : E → E) (x : E) (V : E → ℝ≥0) : Prop :=
  ∃ lo up : ℝ≥0 ≃o ℝ≥0, (∀ y, lo (nnDist y x) ≤ V y) ∧ (∀ y, V y ≤ up (nnDist y x)) ∧
    ∀ y, V (F y) ≤ V y

/-- A point `x₀ : E` as a morphism `1 ⟶ E` of `Type`. -/
def pt {E : Type} (x₀ : E) : 𝟙_ Type ⟶ E := ↾fun _ => x₀

omit [MetricSpace E] in
/-- The categorical equilibrium condition for the discrete flow says `Fᵏ x* = x*` for all `k`. -/
theorem discrete_isEquilibrium_iff (F : E → E) (x : E) :
    (discreteFlow F).IsEquilibrium (pt x) ↔ ∀ k : ℕ, F^[k] x = x := by
  constructor
  · intro h k
    have := congrArg (fun f : (ℕ : Type) ⟶ E => f k) h
    simpa [pt, discreteFlow, flowOfAction] using this
  · intro h
    ext k
    simpa [pt, discreteFlow, flowOfAction] using h k

/-- Categorical stability of the discrete flow is the pointwise statement. -/
theorem discrete_isStable_iff (F : E → E) (x : E) :
    (metricSetting ℕ E).IsStable (discreteFlow F) (pt x) ↔ DiscreteStable F x := by
  have hfix : (∀ k : ℕ, F^[k] x = x) ↔ F x = x := by
    refine ⟨fun h => h 1, fun h k => ?_⟩
    exact Function.iterate_fixed h k
  constructor
  · rintro ⟨hE, α, hα⟩
    refine ⟨hfix.1 ((discrete_isEquilibrium_iff F x).1 hE), classKToOrderIso α, fun k y => ?_⟩
    exact hα (k, y)
  · rintro ⟨hF, α, hα⟩
    refine ⟨(discrete_isEquilibrium_iff F x).2 (hfix.2 hF), classKOfOrderIso α, fun p => ?_⟩
    exact hα p.1 p.2

/-- A categorical Lyapunov morphism for the discrete flow is the pointwise Lyapunov function. -/
theorem discrete_lyapunov_iff (F : E → E) (x : E) (V : E → ℝ≥0) :
    Nonempty ((metricSetting ℕ E).LyapunovMorphism (discreteFlow F) (pt x) (↾V)) ↔
      DiscreteLyapunov F x V := by
  constructor
  · rintro ⟨hV⟩
    refine ⟨classKToOrderIso hV.posDef.lower, classKToOrderIso hV.posDef.upper,
      fun y => hV.posDef.lower_le y, fun y => hV.posDef.le_upper y, fun y => ?_⟩
    exact hV.decrescent (1, y)
  · rintro ⟨lo, up, hlo, hup, hdec⟩
    have hk : ∀ (k : ℕ) y, V (F^[k] y) ≤ V y := fun k y => by
      induction k generalizing y with
      | zero => exact le_rfl
      | succ k ih => rw [Function.iterate_succ_apply]; exact (ih _).trans (hdec y)
    exact ⟨⟨⟨classKOfOrderIso lo, classKOfOrderIso up, fun y => hlo y, fun y => hup y⟩,
      fun p => hk p.1 p.2⟩⟩

/-- **Proposition 2** (Paper I, Section 4.2), with Definition 8's squeeze for "positive definite".
A fixed point `x*` of `F` is stable exactly when a pointwise Lyapunov function exists.
The direction from `V` to stability is Theorem 1, the converse is Theorem 2. -/
theorem discreteStable_iff_exists_lyapunov (F : E → E) (x : E) :
    DiscreteStable F x ↔ ∃ V : E → ℝ≥0, DiscreteLyapunov F x V := by
  rw [← discrete_isStable_iff]
  constructor
  · intro h
    obtain ⟨V, hV⟩ := StabilitySetting.exists_lyapunov nnrealLocalSuprema h
    exact ⟨V, (discrete_lyapunov_iff F x V).1 hV⟩
  · rintro ⟨V, hV⟩
    obtain ⟨hV'⟩ := (discrete_lyapunov_iff F x V).2 hV
    exact hV'.isStable hV'.isEquilibrium

/-- **Lemma 5.** A stable fixed point is stable in the classical `ε`-`δ` sense. -/
theorem eps_delta_of_stable {F : E → E} {x : E} (h : DiscreteStable F x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ k y, dist y x < δ → dist (F^[k] y) x < ε := by
  obtain ⟨-, α, hα⟩ := h
  set ε' : ℝ≥0 := ⟨ε, hε.le⟩ with hε'
  set δ : ℝ≥0 := α.symm ε' with hδ
  have hαδ : α δ = ε' := α.apply_symm_apply ε'
  have hδpos : 0 < δ := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    have h00 : α 0 = 0 := by simpa using α.map_bot
    have : ε' = 0 := by rw [← hαδ, h0, h00]
    exact hε.ne' (congrArg NNReal.toReal this)
  refine ⟨δ, hδpos, fun k y hy => ?_⟩
  have h1 : nnDist y x < δ := by rwa [← NNReal.coe_lt_coe, coe_nnDist]
  have h2 : α (nnDist y x) < ε' := hαδ ▸ α.strictMono h1
  have h3 := NNReal.coe_lt_coe.2 ((hα k y).trans_lt h2)
  rw [← coe_nnDist]
  exact h3

end TypeSetting

end LeanInterp.CategoricalLyapunov
