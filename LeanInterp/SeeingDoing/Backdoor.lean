import LeanInterp.SeeingDoing.Basic
import LeanInterp.CausalAbstraction.Intervention

/-!
# Doing is a hard intervention in a causal model with noise

`Basic.lean` writes doing as a formula, `∑_θ p(θ) p(y | x, θ)`. This file derives the formula
from the library's causal models (Geiger et al., Section 2.1; `CausalAbstraction.CausalModel`)
and their hard interventions (Definition 9; `CausalAbstraction.hard`).

The causal model has three variables: the latent, the action and the outcome. Their mechanisms
read three independent **noise** values `u₁, u₂, u₃`:

  `θ := latentOf u₁`,   `x := actOf θ u₂`,   `y := outOf θ x u₃`.

For each noise value the model has exactly one solution (`mem_solutions_iff`). The hard
intervention `x := x₀` replaces the mechanism of the action by a constant. Its model again has
exactly one solution, in which the latent keeps its mechanism and the outcome reads `x₀`
(`mem_solutions_hard_iff`). Averaging over the noise:

* **The law of the outcome in the intervened model is doing** (`doLaw_eq_doing`):
  `P(y | do(x₀)) = ∑_θ p(θ) p(y | x₀, θ)` for the kernels the noise induces (`toConfounded`).
* **The observational joint law of the model is the joint of the generator**
  (`jointLaw_eq_joint`). So conditioning on the action in the unintervened model is seeing
  (`seeing_eq_jointLaw_div`).

This is Pearl's construction of `do` from a structural model, written with the library's hard
interventions; the backdoor formula is a consequence. In Ortega's prize model the hard
intervention gives the prize with probability `1/2` while observation gives it surely
(`prizeNoise_doLaw`, `prizeNoise_seeing`).

## Main declarations

* `Var`, `Val`, `NoiseModel`, `NoiseModel.model`, `NoiseModel.solution`,
  `NoiseModel.doSolution`, `NoiseModel.toConfounded`.
* `mem_solutions_iff`, `mem_solutions_hard_iff`.
* `doLaw`, `doLaw_eq_doing`, `jointLaw`, `jointLaw_eq_joint`, `seeing_eq_jointLaw_div`.
* `prizeNoise`, `prizeNoise_doLaw`, `prizeNoise_seeing`.
-/

namespace LeanInterp.SeeingDoing

open Finset CausalAbstraction

universe u

/-- The three variables of a confounded generator: the latent, the action and the outcome. -/
inductive Var
  /-- The hidden latent `θ`: the author, persona or mode. -/
  | latent
  /-- The action `x`: the text the latent writes. -/
  | act
  /-- The outcome `y`: what follows the text. -/
  | out
  deriving DecidableEq

/-- The values of the three variables: `Θ` for the latent, `X` for the action, `Y` for the
outcome. -/
def Val (Θ X Y : Type u) : Var → Type u
  | .latent => Θ
  | .act => X
  | .out => Y

/-- A **causal model with noise** for a confounded generator. Three independent noise values
`u₁, u₂, u₃` with weights `w₁, w₂, w₃` drive three deterministic mechanisms. -/
structure NoiseModel (Θ X Y U₁ U₂ U₃ : Type u) where
  /-- The mechanism of the latent: `θ = latentOf u₁`. -/
  latentOf : U₁ → Θ
  /-- The mechanism of the action: `x = actOf θ u₂`. -/
  actOf : Θ → U₂ → X
  /-- The mechanism of the outcome: `y = outOf θ x u₃`. -/
  outOf : Θ → X → U₃ → Y
  /-- The weight of each value of the first noise. -/
  w₁ : U₁ → ℝ
  /-- The weight of each value of the second noise. -/
  w₂ : U₂ → ℝ
  /-- The weight of each value of the third noise. -/
  w₃ : U₃ → ℝ

namespace NoiseModel

variable {Θ X Y U₁ U₂ U₃ : Type u} (N : NoiseModel Θ X Y U₁ U₂ U₃)

/-- The **deterministic causal model** at the noise value `(u₁, u₂, u₃)`, in the library's sense
(Geiger et al., Definition 5): one mechanism per variable, reading the total setting. -/
def model (u₁ : U₁) (u₂ : U₂) (u₃ : U₃) : CausalModel (Val Θ X Y) where
  mech
    | .latent => fun _ => N.latentOf u₁
    | .act => fun v => N.actOf (v .latent) u₂
    | .out => fun v => N.outOf (v .latent) (v .act) u₃

/-- The **solution** at the noise value `(u₁, u₂, u₃)`: run the three mechanisms in order. -/
def solution (u₁ : U₁) (u₂ : U₂) (u₃ : U₃) : TotalSetting (Val Θ X Y)
  | .latent => N.latentOf u₁
  | .act => N.actOf (N.latentOf u₁) u₂
  | .out => N.outOf (N.latentOf u₁) (N.actOf (N.latentOf u₁) u₂) u₃

/-- The **solution under the hard intervention `x := x₀`**: the latent keeps its mechanism, the
action is `x₀`, and the outcome reads `x₀`. -/
def doSolution (x₀ : X) (u₁ : U₁) (u₃ : U₃) : TotalSetting (Val Θ X Y)
  | .latent => N.latentOf u₁
  | .act => x₀
  | .out => N.outOf (N.latentOf u₁) x₀ u₃

/-- **The model has exactly one solution** at each noise value. -/
theorem mem_solutions_iff (u₁ : U₁) (u₂ : U₂) (u₃ : U₃) (v : TotalSetting (Val Θ X Y)) :
    v ∈ (N.model u₁ u₂ u₃).solutions ↔ v = N.solution u₁ u₂ u₃ := by
  constructor
  · intro h
    have hθ : v .latent = N.latentOf u₁ := h .latent
    have hx : v .act = N.actOf (N.latentOf u₁) u₂ := by
      rw [h .act]; change N.actOf (v .latent) u₂ = _; rw [hθ]
    have hy : v .out = N.outOf (N.latentOf u₁) (N.actOf (N.latentOf u₁) u₂) u₃ := by
      rw [h .out]; change N.outOf (v .latent) (v .act) u₃ = _; rw [hθ, hx]
    funext V
    cases V
    exacts [hθ, hx, hy]
  · rintro rfl V
    cases V <;> rfl

/-- **The hard intervention `x := x₀` has exactly one solution** at each noise value: the latent
keeps its mechanism and the outcome reads `x₀` (Definition 9, through `mem_solutions_hard`). -/
theorem mem_solutions_hard_iff (x₀ : X) (u₁ : U₁) (u₂ : U₂) (u₃ : U₃)
    (v : TotalSetting (Val Θ X Y)) :
    v ∈ ((N.model u₁ u₂ u₃).intervene (hard (.single Var.act x₀))).solutions ↔
      v = N.doSolution x₀ u₁ u₃ := by
  rw [mem_solutions_hard]
  constructor
  · rintro ⟨hagree, hrest⟩
    have hx : v .act = x₀ := hagree .act x₀ (PartialSetting.single_same _ _)
    have hθ : v .latent = N.latentOf u₁ :=
      hrest .latent (PartialSetting.single_ne _ (by decide))
    have hy : v .out = N.outOf (N.latentOf u₁) x₀ u₃ := by
      rw [hrest .out (PartialSetting.single_ne _ (by decide))]
      change N.outOf (v .latent) (v .act) u₃ = _
      rw [hθ, hx]
    funext V
    cases V
    exacts [hθ, hx, hy]
  · rintro rfl
    refine ⟨fun V x hV => ?_, fun V hV => ?_⟩
    · cases V
      · simp [PartialSetting.single] at hV
      · simp only [PartialSetting.single, dite_true] at hV
        exact Option.some.inj hV
      · simp [PartialSetting.single] at hV
    · cases V
      · rfl
      · simp [PartialSetting.single] at hV
      · rfl

/-- The latent of a total setting. -/
def latentVal (v : TotalSetting (Val Θ X Y)) : Θ := v .latent

/-- The action of a total setting. -/
def actVal (v : TotalSetting (Val Θ X Y)) : X := v .act

/-- The outcome of a total setting. -/
def outVal (v : TotalSetting (Val Θ X Y)) : Y := v .out

/-- A product of three indicators, rearranged: the event "latent `θ`, action `x`, outcome `y`"
splits into one condition per mechanism, each read at the fixed values. -/
theorem weight_ite_and [DecidableEq Θ] [DecidableEq X] [DecidableEq Y] (θ : Θ) (x : X) (y : Y)
    (u₁ : U₁) (u₂ : U₂) (u₃ : U₃) :
    N.w₁ u₁ * N.w₂ u₂ * N.w₃ u₃ *
      (if latentVal (N.solution u₁ u₂ u₃) = θ ∧ actVal (N.solution u₁ u₂ u₃) = x ∧
        outVal (N.solution u₁ u₂ u₃) = y then 1 else 0) =
      (if N.latentOf u₁ = θ then N.w₁ u₁ else 0) * (if N.actOf θ u₂ = x then N.w₂ u₂ else 0) *
        (if N.outOf θ x u₃ = y then N.w₃ u₃ else 0) := by
  change _ * (if N.latentOf u₁ = θ ∧ N.actOf (N.latentOf u₁) u₂ = x ∧
    N.outOf (N.latentOf u₁) (N.actOf (N.latentOf u₁) u₂) u₃ = y then (1 : ℝ) else 0) = _
  by_cases h₁ : N.latentOf u₁ = θ
  · subst h₁
    by_cases h₂ : N.actOf (N.latentOf u₁) u₂ = x
    · subst h₂
      by_cases h₃ : N.outOf (N.latentOf u₁) (N.actOf (N.latentOf u₁) u₂) u₃ = y
      · simp [h₃]
      · simp [h₃]
    · simp [h₂]
  · simp [h₁]

variable [Fintype Θ] [Fintype U₁] [Fintype U₂] [Fintype U₃] [DecidableEq Θ] [DecidableEq X]
  [DecidableEq Y]

/-- The **confounded generator** that the noise induces: `p(θ)` is the weight of the noise values
with `latentOf u₁ = θ`, and likewise for the action and outcome kernels. -/
def toConfounded : Confounded Θ X Y where
  prior θ := ∑ u₁, if N.latentOf u₁ = θ then N.w₁ u₁ else 0
  act θ x := ∑ u₂, if N.actOf θ u₂ = x then N.w₂ u₂ else 0
  out θ x y := ∑ u₃, if N.outOf θ x u₃ = y then N.w₃ u₃ else 0

/-- **The law of the outcome under the hard intervention `x := x₀`**: the total noise weight of
the intervened solutions whose outcome is `y`. -/
def doLaw (x₀ : X) (y : Y) : ℝ :=
  ∑ u₁, ∑ u₂, ∑ u₃, N.w₁ u₁ * N.w₂ u₂ * N.w₃ u₃ *
    if outVal (N.doSolution x₀ u₁ u₃) = y then 1 else 0

/-- **The observational joint law** of the model: the total noise weight of the solutions with
latent `θ`, action `x` and outcome `y`. -/
def jointLaw (θ : Θ) (x : X) (y : Y) : ℝ :=
  ∑ u₁, ∑ u₂, ∑ u₃, N.w₁ u₁ * N.w₂ u₂ * N.w₃ u₃ *
    if latentVal (N.solution u₁ u₂ u₃) = θ ∧ actVal (N.solution u₁ u₂ u₃) = x ∧
      outVal (N.solution u₁ u₂ u₃) = y then 1 else 0

/-- Grouping a sum over noise values by the latent they produce. -/
theorem sum_latent (g : Θ → ℝ) :
    ∑ u₁, N.w₁ u₁ * g (N.latentOf u₁) = ∑ θ, N.toConfounded.prior θ * g θ := by
  simp only [toConfounded, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun u₁ _ => by rw [sum_ite_eq]; simp

/-- **Doing is the hard intervention.** If the action noise has total weight `1`, the law of the
outcome in the intervened model is `∑_θ p(θ) p(y | x₀, θ)`. -/
theorem doLaw_eq_doing (hw₂ : ∑ u₂, N.w₂ u₂ = 1) (x₀ : X) (y : Y) :
    N.doLaw x₀ y = N.toConfounded.doing x₀ y := by
  have hinner : ∀ u₁, ∑ u₂, ∑ u₃, N.w₁ u₁ * N.w₂ u₂ * N.w₃ u₃ *
      (if outVal (N.doSolution x₀ u₁ u₃) = y then 1 else 0) =
      N.w₁ u₁ * N.toConfounded.out (N.latentOf u₁) x₀ y := fun u₁ => by
    have : ∀ u₂ u₃, N.w₁ u₁ * N.w₂ u₂ * N.w₃ u₃ *
        (if outVal (N.doSolution x₀ u₁ u₃) = y then 1 else 0) =
        N.w₁ u₁ * N.w₂ u₂ * (if N.outOf (N.latentOf u₁) x₀ u₃ = y then N.w₃ u₃ else 0) :=
      fun u₂ u₃ => by
        change _ * (if N.outOf (N.latentOf u₁) x₀ u₃ = y then (1 : ℝ) else 0) = _
        split_ifs <;> ring
    simp only [this, ← mul_sum, ← sum_mul, hw₂, mul_one, toConfounded]
  simp only [doLaw, hinner]
  exact N.sum_latent fun θ => N.toConfounded.out θ x₀ y

omit [Fintype Θ] [DecidableEq Θ] [DecidableEq X] [DecidableEq Y] in
/-- A triple sum of a product splits into a product of three sums. -/
theorem sum_mul_sum_mul_sum (f : U₁ → ℝ) (g : U₂ → ℝ) (h : U₃ → ℝ) :
    ∑ i, ∑ j, ∑ k, f i * g j * h k = (∑ i, f i) * (∑ j, g j) * (∑ k, h k) := by
  rw [sum_mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]

omit [Fintype Θ] in
/-- **The observational joint is the generator's joint.** The noise weight of the solutions with
latent `θ`, action `x` and outcome `y` is `p(θ) p(x | θ) p(y | x, θ)` for the induced kernels. -/
theorem jointLaw_eq_joint (θ : Θ) (x : X) (y : Y) :
    N.jointLaw θ x y = N.toConfounded.joint θ x y := by
  simp only [jointLaw, N.weight_ite_and θ x y, Confounded.joint, toConfounded]
  exact sum_mul_sum_mul_sum _ _ _

/-- **Seeing is conditioning in the unintervened model**: `p(y | x)` is the observational joint
law summed over latents, divided by the evidence. -/
theorem seeing_eq_jointLaw_div (x : X) (y : Y) :
    N.toConfounded.seeing x y = (∑ θ, N.jointLaw θ x y) / N.toConfounded.evidence x := by
  simp only [jointLaw_eq_joint, Confounded.seeing_eq_joint_div]

end NoiseModel

/-! ### Sanity: Ortega's prize model as a causal model -/

/-- **Ortega's prize model with noise.** The first noise is a fair coin that places the prize.
The expert opens the box with the prize, and the outcome is the prize exactly when the opened box
holds it. The second and third noises are trivial. -/
noncomputable def prizeNoise : NoiseModel Bool Bool Bool Bool Unit Unit where
  latentOf u₁ := u₁
  actOf θ _ := θ
  outOf θ x _ := x == θ
  w₁ _ := 1 / 2
  w₂ _ := 1
  w₃ _ := 1

/-- **The hard intervention `x := true` gives the prize with probability `1/2`.** -/
theorem prizeNoise_doLaw : prizeNoise.doLaw true true = 1 / 2 := by
  norm_num [NoiseModel.doLaw, NoiseModel.doSolution, NoiseModel.outVal, prizeNoise]

/-- **Observing `x = true` gives the prize surely**: in the unintervened model the conditional
of the outcome given the action is `1`. -/
theorem prizeNoise_seeing : prizeNoise.toConfounded.seeing true true = 1 := by
  rw [NoiseModel.seeing_eq_jointLaw_div]
  norm_num [NoiseModel.jointLaw, NoiseModel.solution, NoiseModel.latentVal, NoiseModel.actVal,
    NoiseModel.outVal, Confounded.evidence, NoiseModel.toConfounded, prizeNoise]

end LeanInterp.SeeingDoing
