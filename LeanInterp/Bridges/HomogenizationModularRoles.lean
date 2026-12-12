import LeanInterp.Bridges.HomogenizationModular
import LeanInterp.PersonaGeometry.RoleDecomposition

/-!
# Bridge: role mediation of spillover (Homogenization Section 8 and the persona decomposition)

The post "Persona Corruption and Role Miscasting in Emergent Misalignment"
(`PersonaGeometry.RoleDecomposition`) models a response to a prompt `c` as a choice of role
followed by a response in that role: `P(y | c) = ∑ᵣ P(r | c) P(y | r)`. A role is a character
the model can play, such as the assistant. Here `πᵣ = P(r | c)` is the **role elicitation** and
`ρᵣ = P(· | r)` the **behavior law** of role `r`. The law of responses is the mixture
`∑ᵣ πᵣ ρᵣ` (`mixtureLaw`). The mean of a protected observable `f` under role `r` is `mᵣ(f)`
(`roleMean`). The mean under the mixture is the weighted average `∑ᵣ πᵣ mᵣ(f)`
(`sum_mixtureLaw_mul`, the post's `mixtureRate`).

**Miscasting** is a change in how often each role is played. **Corruption** is a change in how a
role behaves. We write `π′` and `ρ′` for the elicitation and role laws after training,
`Δπᵣ = π′ᵣ − πᵣ` and `Δmᵣ = m′ᵣ − mᵣ`. Under a reward at strength `β` we write `π^β` for the
tilted elicitation (`roleTilt`). A targeted reward can change protected behavior through the role
weights alone, even when no role changes its own behavior. This is the **miscasting channel**.

* `protected_change_split`: a change of protected mean splits into a miscasting part
  `∑ᵣ Δπᵣ mᵣ(f)` and a corruption part `∑ᵣ π′ᵣ Δmᵣ(f)` (`miscastingFirst_sum`).
* `miscasting_channel`, `miscasting_channel_eq_zero_of_const`: with the role laws fixed only the
  miscasting part remains, and it vanishes when every role has the same protected mean.
* `tilt_mixtureLaw`: **tilting a mixture tilts each role and reweights the roles.** The tilt of
  `∑ᵣ πᵣ ρᵣ` by `R` is the mixture of the tilted roles with weights `πᵣ Zᵣ / ∑ₛ πₛ Zₛ`, where
  `Zᵣ = E_{ρᵣ}[e^{β R}]` (`roleTilt`).
* `tilt_protected_change_of_within_role_independent`: if within every role the protected
  behavior is independent of the targeted behavior, a targeted reward changes the protected mean
  through the miscasting channel only: `Δ E[φ(U)] = ∑ᵣ (π^β_r − πᵣ) mᵣ(φ ∘ U)`.
* `tilt_protected_fixed_of_roles_agree`: if moreover every role has the same protected mean,
  modularity holds for that observable.
* `twoRoles_miscasting`: two roles, each with independent targeted and protected bits. The
  reward `R(y)` = targeted bit of `y`, at `β = log 3`, moves the elicitation of role `0` from
  `1/2` to `5/8` and the protected mean from `1/2` to `7/16`. No role's protected behavior
  changes.
-/

namespace LeanInterp.Bridges

open Finset LeanInterp LeanInterp.Homogenization LeanInterp.PersonaGeometry

variable {Y Rl : Type*} [Fintype Y] [Fintype Rl] {α γ : Type*}

/-! ### Behavior as a mixture over roles -/

section Mixture

/-- **The law of responses as a mixture over roles**, `P(y) = ∑ᵣ πᵣ ρᵣ(y)`. -/
def mixtureLaw (π : Rl → ℝ) (ρ : Rl → Y → ℝ) (y : Y) : ℝ := ∑ r, π r * ρ r y

/-- **The mean of an observable under one role**, `mᵣ(f) = ∑_y ρᵣ(y) f(y)`. -/
def roleMean (ρ : Rl → Y → ℝ) (f : Y → ℝ) (r : Rl) : ℝ := ∑ y, ρ r y * f y

/-- A mixture of probability vectors with probability weights is a probability vector. -/
theorem mixtureLaw_isProbabilityVector {π : Rl → ℝ} {ρ : Rl → Y → ℝ}
    (hπ : IsProbabilityVector π) (hρ : ∀ r, IsProbabilityVector (ρ r)) :
    IsProbabilityVector (mixtureLaw π ρ) := by
  refine ⟨fun y => sum_nonneg fun r _ => mul_nonneg (hπ.1 r) ((hρ r).1 y), ?_⟩
  simp only [mixtureLaw]
  rw [sum_comm]
  simp only [← mul_sum, (hρ _).2, mul_one, hπ.2]

/-- **The law of total expectation over roles**: the mean of `f` under the mixture is
`∑ᵣ πᵣ mᵣ(f)`, the persona post's `mixtureRate` with the role means as rates. -/
theorem sum_mixtureLaw_mul (π : Rl → ℝ) (ρ : Rl → Y → ℝ) (f : Y → ℝ) :
    ∑ y, mixtureLaw π ρ y * f y = mixtureRate π (roleMean ρ f) := by
  simp only [mixtureLaw, roleMean, mixtureRate, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_congr rfl fun y _ => by ring

/-- **A change of protected mean splits into miscasting and corruption.** From elicitation `π`
and role laws `ρ` to `π′` and `ρ′`:
`Δ E[f] = ∑ᵣ (π′ᵣ − πᵣ) mᵣ(f) + ∑ᵣ π′ᵣ (m′ᵣ(f) − mᵣ(f))`. -/
theorem protected_change_split (π π' : Rl → ℝ) (ρ ρ' : Rl → Y → ℝ) (f : Y → ℝ) :
    ∑ y, mixtureLaw π' ρ' y * f y - ∑ y, mixtureLaw π ρ y * f y =
      ∑ r, (π' r - π r) * roleMean ρ f r + ∑ r, π' r * (roleMean ρ' f r - roleMean ρ f r) := by
  rw [sum_mixtureLaw_mul, sum_mixtureLaw_mul,
    ← miscastingFirst_sum π (roleMean ρ f) π' (roleMean ρ' f)]
  rfl

/-- **The miscasting channel.** With the role laws fixed, a change of elicitation moves the
protected mean by `∑ᵣ (π′ᵣ − πᵣ) mᵣ(f)`. -/
theorem miscasting_channel (π π' : Rl → ℝ) (ρ : Rl → Y → ℝ) (f : Y → ℝ) :
    ∑ y, mixtureLaw π' ρ y * f y - ∑ y, mixtureLaw π ρ y * f y =
      ∑ r, (π' r - π r) * roleMean ρ f r := by
  rw [protected_change_split]
  simp only [sub_self, mul_zero, sum_const_zero, add_zero]

/-- **Roles that agree on the protected mean close the miscasting channel.** If every role has
protected mean `c` and the elicitations have the same total, a change of elicitation leaves the
protected mean fixed. -/
theorem miscasting_channel_eq_zero_of_const {π π' : Rl → ℝ} (hπ : ∑ r, π r = ∑ r, π' r)
    (ρ : Rl → Y → ℝ) {f : Y → ℝ} {c : ℝ} (hc : ∀ r, roleMean ρ f r = c) :
    ∑ y, mixtureLaw π' ρ y * f y - ∑ y, mixtureLaw π ρ y * f y = 0 := by
  rw [miscasting_channel]
  simp only [hc, ← sum_mul, sum_sub_distrib, hπ, sub_self, zero_mul]

end Mixture

/-! ### Tilting a mixture -/

section Tilt

/-- **The tilted role elicitation** `π^β_r = πᵣ Zᵣ / ∑ₛ πₛ Zₛ`, with `Zᵣ = ∑_y ρᵣ(y) e^{β R(y)}`
the normalizer of role `r`. Roles whose responses earn more reward gain weight. -/
noncomputable def roleTilt (π : Rl → ℝ) (ρ : Rl → Y → ℝ) (R : Y → ℝ) (β : ℝ) (r : Rl) : ℝ :=
  π r * tiltNorm (ρ r) R β / ∑ s, π s * tiltNorm (ρ s) R β

/-- The normalizer of a mixture is the mixture of the normalizers. -/
theorem tiltNorm_mixtureLaw (π : Rl → ℝ) (ρ : Rl → Y → ℝ) (R : Y → ℝ) (β : ℝ) :
    tiltNorm (mixtureLaw π ρ) R β = ∑ r, π r * tiltNorm (ρ r) R β := by
  simp only [tiltNorm, mixtureLaw, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_congr rfl fun y _ => by ring

/-- **Tilting a mixture tilts each role and reweights the roles.** For role laws that are
probability vectors, the tilt of `∑ᵣ πᵣ ρᵣ` by `R` at strength `β` is the mixture of the tilted
role laws with the tilted elicitation `roleTilt`. -/
theorem tilt_mixtureLaw (π : Rl → ℝ) {ρ : Rl → Y → ℝ} (hρ : ∀ r, IsProbabilityVector (ρ r))
    (R : Y → ℝ) (β : ℝ) :
    tilt (mixtureLaw π ρ) R β = mixtureLaw (roleTilt π ρ R β) fun r => tilt (ρ r) R β := by
  funext y
  have hZ : ∀ r, tiltNorm (ρ r) R β ≠ 0 := fun r => (tiltNorm_pos (hρ r) R β).ne'
  rw [tilt_eq, tiltNorm_mixtureLaw]
  simp only [mixtureLaw, roleTilt, tilt_eq, sum_mul, sum_div]
  refine sum_congr rfl fun r _ => ?_
  have := hZ r
  field_simp

/-- **The protected change under a tilt splits into miscasting and corruption.**
`Δ E[f] = ∑ᵣ (π^β_r − πᵣ) mᵣ(f) + ∑ᵣ π^β_r (m^β_r(f) − mᵣ(f))`, where `m^β_r` is the mean
under the tilted role law. -/
theorem tilt_protected_change_split (π : Rl → ℝ) {ρ : Rl → Y → ℝ}
    (hρ : ∀ r, IsProbabilityVector (ρ r)) (R : Y → ℝ) (β : ℝ) (f : Y → ℝ) :
    ∑ y, tilt (mixtureLaw π ρ) R β y * f y - ∑ y, mixtureLaw π ρ y * f y =
      ∑ r, (roleTilt π ρ R β r - π r) * roleMean ρ f r +
        ∑ r, roleTilt π ρ R β r *
          (roleMean (fun r => tilt (ρ r) R β) f r - roleMean ρ f r) := by
  rw [tilt_mixtureLaw π hρ, protected_change_split]

/-- **Within-role independence leaves only the miscasting channel.** If within every role the
protected behavior `U` is independent of the targeted behavior `T`, a targeted reward `g ∘ T`
changes the mean of every `φ ∘ U` only through the role weights:
`Δ E[φ(U)] = ∑ᵣ (π^β_r − πᵣ) mᵣ(φ ∘ U)`. -/
theorem tilt_protected_change_of_within_role_independent (π : Rl → ℝ) {ρ : Rl → Y → ℝ}
    (hρ : ∀ r, IsProbabilityVector (ρ r)) {U : Y → α} {T : Y → γ}
    (hind : ∀ r, IndependentUnder (ρ r) U T) (g : γ → ℝ) (β : ℝ) (φ : α → ℝ) :
    ∑ y, tilt (mixtureLaw π ρ) (fun y => g (T y)) β y * φ (U y) -
        ∑ y, mixtureLaw π ρ y * φ (U y) =
      ∑ r, (roleTilt π ρ (fun y => g (T y)) β r - π r) * roleMean ρ (fun y => φ (U y)) r := by
  rw [tilt_protected_change_split π hρ]
  have hfix : ∀ r, roleMean (fun r => tilt (ρ r) (fun y => g (T y)) β) (fun y => φ (U y)) r =
      roleMean ρ (fun y => φ (U y)) r := fun r =>
    sum_tilt_mul_of_independentUnder (hρ r) (hind r) g β φ
  simp only [hfix, sub_self, mul_zero, sum_const_zero, add_zero]

/-- The tilted elicitation of a probability vector is a probability vector. -/
theorem roleTilt_isProbabilityVector {π : Rl → ℝ} (hπ : IsProbabilityVector π) {ρ : Rl → Y → ℝ}
    (hρ : ∀ r, IsProbabilityVector (ρ r)) (R : Y → ℝ) (β : ℝ) :
    IsProbabilityVector (roleTilt π ρ R β) := by
  have hZ : 0 < ∑ s, π s * tiltNorm (ρ s) R β := by
    rw [← tiltNorm_mixtureLaw]
    exact tiltNorm_pos (mixtureLaw_isProbabilityVector hπ hρ) R β
  refine ⟨fun r => div_nonneg (mul_nonneg (hπ.1 r) (tiltNorm_pos (hρ r) R β).le) hZ.le, ?_⟩
  simp only [roleTilt, ← sum_div]
  exact div_self hZ.ne'

/-- **Modularity through roles.** If within every role `U` is independent of `T`, and every role
has the same protected mean `c` of `φ ∘ U`, then a targeted reward leaves that protected mean
fixed at every strength. -/
theorem tilt_protected_fixed_of_roles_agree {π : Rl → ℝ} (hπ : IsProbabilityVector π)
    {ρ : Rl → Y → ℝ} (hρ : ∀ r, IsProbabilityVector (ρ r)) {U : Y → α} {T : Y → γ}
    (hind : ∀ r, IndependentUnder (ρ r) U T) (g : γ → ℝ) (β : ℝ) {φ : α → ℝ} {c : ℝ}
    (hc : ∀ r, roleMean ρ (fun y => φ (U y)) r = c) :
    ∑ y, tilt (mixtureLaw π ρ) (fun y => g (T y)) β y * φ (U y) =
      ∑ y, mixtureLaw π ρ y * φ (U y) := by
  have h := tilt_protected_change_of_within_role_independent π hρ hind g β φ
  simp only [hc, ← sum_mul, sum_sub_distrib, (roleTilt_isProbabilityVector hπ hρ _ β).2, hπ.2,
    sub_self, zero_mul] at h
  linarith

end Tilt

/-! ### Two roles: the miscasting channel at work -/

section TwoRoles

/-- The targeted bit of four responses: `0, 0, 1, 1`. Response `i` encodes the pair (targeted
bit, protected bit): `0 ↦ (0, 0)`, `1 ↦ (0, 1)`, `2 ↦ (1, 0)`, `3 ↦ (1, 1)`. -/
noncomputable def fourTargeted : Fin 4 → ℝ := ![0, 0, 1, 1]

/-- The protected bit of four responses: `0, 1, 0, 1`. -/
noncomputable def fourProtected : Fin 4 → ℝ := ![0, 1, 0, 1]

/-- **Two roles.** Role `0` shows the targeted bit with probability `3/4` and the protected bit
with probability `1/4`, independently. Role `1` shows them with probabilities `1/4` and `3/4`,
independently. So role `0` gives `(t, u)` probability `P(t) P(u)`: `(0,0) ↦ 1/4 · 3/4 = 3/16`,
`(0,1) ↦ 1/16`, `(1,0) ↦ 9/16`, `(1,1) ↦ 3/16`. -/
noncomputable def twoRoleLaws : Fin 2 → Fin 4 → ℝ :=
  ![![3 / 16, 1 / 16, 9 / 16, 3 / 16], ![3 / 16, 9 / 16, 1 / 16, 3 / 16]]

/-- Each role is elicited with probability `1/2`. -/
noncomputable def halfHalf : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Each role law is a probability vector. -/
theorem twoRoleLaws_isProbabilityVector (r : Fin 2) : IsProbabilityVector (twoRoleLaws r) := by
  refine ⟨fun y => ?_, ?_⟩ <;> fin_cases r
  all_goals first
    | (fin_cases y <;> norm_num [twoRoleLaws])
    | norm_num [twoRoleLaws, Fin.sum_univ_four]

/-- The elicitation is a probability vector. -/
theorem halfHalf_isProbabilityVector : IsProbabilityVector halfHalf :=
  ⟨fun r => by fin_cases r <;> norm_num [halfHalf], by norm_num [halfHalf, Fin.sum_univ_two]⟩

/-- **Within each role the two bits are independent.** -/
theorem twoRoles_independent (r : Fin 2) :
    IndependentUnder (twoRoleLaws r) fourProtected fourTargeted := by
  intro φ ψ
  fin_cases r <;>
  · simp only [Fin.sum_univ_four, twoRoleLaws, fourProtected, fourTargeted, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one]
    ring

/-- The role normalizers at `β = log 3`: `Z₀ = 5/2` and `Z₁ = 3/2`. We pick `β = log 3` so that
`e^β = 3`. -/
theorem twoRoles_tiltNorm :
    tiltNorm (twoRoleLaws 0) fourTargeted (Real.log 3) = 5 / 2 ∧
      tiltNorm (twoRoleLaws 1) fourTargeted (Real.log 3) = 3 / 2 := by
  have h3 : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
  constructor <;>
  · simp only [tiltNorm, Fin.sum_univ_four, twoRoleLaws, fourTargeted, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one, Real.exp_zero, h3]
    norm_num

/-- **The tilted elicitation at `β = log 3` is `(5/8, 3/8)`.** Role `0` earns more reward, so it
gains weight. -/
theorem twoRoles_roleTilt :
    roleTilt halfHalf twoRoleLaws fourTargeted (Real.log 3) = ![5 / 8, 3 / 8] := by
  obtain ⟨h0, h1⟩ := twoRoles_tiltNorm
  funext r
  fin_cases r <;>
  · simp only [roleTilt, Fin.sum_univ_two, h0, h1, halfHalf, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one]
    norm_num

/-- The protected means of the two roles are `1/4` and `3/4`. -/
theorem twoRoles_roleMean :
    roleMean twoRoleLaws fourProtected = ![1 / 4, 3 / 4] := by
  funext r
  fin_cases r <;>
  · simp only [roleMean, Fin.sum_univ_four, twoRoleLaws, fourProtected, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one]
    norm_num

/-- **Miscasting moves a protected behavior that no role changes.** With two roles, each with
independent bits, and the reward "targeted bit" at `β = log 3`:

1. no role changes its protected mean (`sum_tilt_mul_of_independentUnder`);
2. the elicitation moves from `(1/2, 1/2)` to `(5/8, 3/8)`;
3. the protected mean moves from `1/2` to `7/16`, by the miscasting part
   `(5/8 − 1/2) · 1/4 + (3/8 − 1/2) · 3/4 = −1/16`.

This is a worked numeric example of `tilt_protected_change_of_within_role_independent`, whose
hypotheses all hold here. -/
theorem twoRoles_miscasting :
    (∀ r, roleMean (fun r => tilt (twoRoleLaws r) fourTargeted (Real.log 3)) fourProtected r =
      roleMean twoRoleLaws fourProtected r) ∧
      roleTilt halfHalf twoRoleLaws fourTargeted (Real.log 3) = ![5 / 8, 3 / 8] ∧
      ∑ y, mixtureLaw halfHalf twoRoleLaws y * fourProtected y = 1 / 2 ∧
      ∑ y, tilt (mixtureLaw halfHalf twoRoleLaws) fourTargeted (Real.log 3) y *
        fourProtected y = 7 / 16 := by
  have hbase : ∑ y, mixtureLaw halfHalf twoRoleLaws y * fourProtected y = 1 / 2 := by
    rw [sum_mixtureLaw_mul, twoRoles_roleMean]
    simp only [mixtureRate, Fin.sum_univ_two, halfHalf, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hchange : ∑ y, tilt (mixtureLaw halfHalf twoRoleLaws) fourTargeted (Real.log 3) y *
        fourProtected y - ∑ y, mixtureLaw halfHalf twoRoleLaws y * fourProtected y =
      ∑ r, (roleTilt halfHalf twoRoleLaws fourTargeted (Real.log 3) r - halfHalf r) *
        roleMean twoRoleLaws fourProtected r :=
    tilt_protected_change_of_within_role_independent halfHalf twoRoleLaws_isProbabilityVector
      twoRoles_independent (fun t => t) (Real.log 3) (fun u => u)
  rw [twoRoles_roleTilt, twoRoles_roleMean, hbase, Fin.sum_univ_two] at hchange
  have e0 : halfHalf 0 = 1 / 2 := rfl
  have e1 : halfHalf 1 = 1 / 2 := rfl
  simp only [e0, e1, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hchange
  refine ⟨fun r => sum_tilt_mul_of_independentUnder (twoRoleLaws_isProbabilityVector r)
    (twoRoles_independent r) (fun t => t) (Real.log 3) (fun u => u), twoRoles_roleTilt, hbase,
    ?_⟩
  linarith

/-- **Two roles that agree on the protected bit.** Role `0` shows the targeted bit with
probability `3/4`, role `1` with probability `1/4`. Both show the protected bit with probability
`1/4`, independently of the targeted bit. -/
noncomputable def agreeRoleLaws : Fin 2 → Fin 4 → ℝ :=
  ![![3 / 16, 1 / 16, 9 / 16, 3 / 16], ![9 / 16, 3 / 16, 3 / 16, 1 / 16]]

/-- Each role law of `agreeRoleLaws` is a probability vector. -/
theorem agreeRoleLaws_isProbabilityVector (r : Fin 2) :
    IsProbabilityVector (agreeRoleLaws r) := by
  refine ⟨fun y => ?_, ?_⟩ <;> fin_cases r
  all_goals first
    | (fin_cases y <;> norm_num [agreeRoleLaws])
    | norm_num [agreeRoleLaws, Fin.sum_univ_four]

/-- Within each role of `agreeRoleLaws` the two bits are independent. -/
theorem agreeRoles_independent (r : Fin 2) :
    IndependentUnder (agreeRoleLaws r) fourProtected fourTargeted := by
  intro φ ψ
  fin_cases r <;>
  · simp only [Fin.sum_univ_four, agreeRoleLaws, fourProtected, fourTargeted, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one]
    ring

/-- Both roles of `agreeRoleLaws` have protected mean `1/4`. -/
theorem agreeRoles_roleMean (r : Fin 2) : roleMean agreeRoleLaws fourProtected r = 1 / 4 := by
  fin_cases r <;>
  · simp only [roleMean, Fin.sum_univ_four, agreeRoleLaws, fourProtected, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one]
    norm_num

/-- **Sanity check for `tilt_protected_fixed_of_roles_agree` and
`miscasting_channel_eq_zero_of_const`.** With two roles that agree on the protected mean, the
reward "targeted bit" leaves the protected mean at `1/4` at every strength. At `β = log 3` the
elicitation still moves from `(1/2, 1/2)` to `(5/8, 3/8)`, so the hypotheses hold in a case where
the roles are reweighted. -/
theorem agreeRoles_modular :
    (∀ β, ∑ y, tilt (mixtureLaw halfHalf agreeRoleLaws) fourTargeted β y * fourProtected y =
      ∑ y, mixtureLaw halfHalf agreeRoleLaws y * fourProtected y) ∧
      roleTilt halfHalf agreeRoleLaws fourTargeted (Real.log 3) = ![5 / 8, 3 / 8] ∧
      ∑ y, mixtureLaw (![5 / 8, 3 / 8]) agreeRoleLaws y * fourProtected y -
        ∑ y, mixtureLaw halfHalf agreeRoleLaws y * fourProtected y = 0 := by
  refine ⟨fun β => tilt_protected_fixed_of_roles_agree halfHalf_isProbabilityVector
    agreeRoleLaws_isProbabilityVector agreeRoles_independent (fun t => t) β (φ := fun u => u)
    agreeRoles_roleMean, ?_, ?_⟩
  · have h3 : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
    have h0 : tiltNorm (agreeRoleLaws 0) fourTargeted (Real.log 3) = 5 / 2 := by
      simp only [tiltNorm, Fin.sum_univ_four, agreeRoleLaws, fourTargeted, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one, Real.exp_zero, h3]
      norm_num
    have h1 : tiltNorm (agreeRoleLaws 1) fourTargeted (Real.log 3) = 3 / 2 := by
      simp only [tiltNorm, Fin.sum_univ_four, agreeRoleLaws, fourTargeted, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one, Real.exp_zero, h3]
      norm_num
    funext r
    fin_cases r <;>
    · simp only [roleTilt, Fin.sum_univ_two, h0, h1, halfHalf, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one]
      norm_num
  · exact miscasting_channel_eq_zero_of_const (by norm_num [halfHalf, Fin.sum_univ_two])
      agreeRoleLaws agreeRoles_roleMean

end TwoRoles

end LeanInterp.Bridges
