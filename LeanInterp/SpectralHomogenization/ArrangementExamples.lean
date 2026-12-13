import LeanInterp.SpectralHomogenization.ArrangementSlots
import LeanInterp.SpectralHomogenization.ArrangementRefit

/-!
# Same components, different arrangements: the mirror and the recode

Two laws on three slots can share every component, every one-slot marginal and every two-slot
marginal, and still have disjoint supports. This file gives the two smallest cases.

* **The mirror, on binary slots.** The even-parity law `D` and the odd-parity law `Q` on
  `{0, 1}³` share every one- and two-slot marginal (`parity_slotMarginal`,
  `parity_pairMarginal`). Their supports are disjoint (`parity_disjoint`), and their three-way
  central moments have opposite signs (`parity_slotCentralMoment`). Every law with the same
  two-slot marginals is a combination of `D` and `Q` (`parity_line`). So in binary slots the only
  alternative to `D` with the same lower marginals is its mirror: an inversion of the dominant
  code.
* **The recode, on three atoms per slot.** Let `D` be uniform on `{y₀ + y₁ + y₂ = 0 mod 3}`.
  Recoding one slot, `y₀ ↦ y₀ + 1`, moves `D` to the law `Q₁` on `{sum = 1}`
  (`classLaw_recode`). `Q₁` keeps the dictionary, every one- and two-slot marginal
  (`classLaw_slotMarginal`, `classLaw_pairMarginal`) and the energy of the three-way interaction
  (`recode_interaction_energy`). Its interaction has cosine `-1/2` with that of `D`, and a part
  orthogonal to it (`recode_interaction_cos`). The mirror law on `{sum ≠ 0}` has cosine `-1`
  (`mirror_interaction_cos`).
* **Recombination reaches an unseen arrangement.** The factorized fit of the even law is uniform.
  It gives the odd tuple `(1, 0, 0)` mass `1/8`, while every tilt of the even law gives it mass
  `0` (`parity_tilt_unseen`).

The interpretive reading is that the sign of the part along the dominant interaction separates
identification from counteridentification, and the orthogonal part is what a recode adds. That
reading is not a theorem here.

## Main declarations

* `pairMarginal`, `evenParityLaw`, `oddParityLaw`, `classLaw`, `mirrorLaw`, `recodeSlot`,
  `interactionInner`.
* `parity_slotMarginal`, `parity_pairMarginal`, `parity_disjoint`, `parity_slotCentralMoment`,
  `parity_line`, `parity_tilt_unseen`.
* `classLaw_recode`, `classLaw_slotMarginal`, `classLaw_pairMarginal`, `mirrorLaw_marginals`,
  `recode_interaction_energy`, `recode_interaction_cos`, `mirror_interaction_cos`.
* Sanity: `arrangementRefit_hypotheses`, `arrangementSlots_hypotheses`.
-/

namespace LeanInterp.SpectralHomogenization

open Finset LeanInterp LeanInterp.Homogenization LeanInterp.BehaviorDynamics

/-! ### Sums over three slots -/

/-- A sum over tuples of `k + 1` slots splits off the first slot. -/
theorem sum_fun_succ {α : Type*} [Fintype α] {k : ℕ} (f : (Fin (k + 1) → α) → ℝ) :
    ∑ y, f y = ∑ a, ∑ y : Fin k → α, f (Fin.cons a y) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => α) _ _ fun _ => rfl).symm

/-- A sum over tuples of three slots is a triple sum over atoms. -/
theorem sum_fun_three {α : Type*} [Fintype α] (f : (Fin 3 → α) → ℝ) :
    ∑ y, f y = ∑ a, ∑ b, ∑ c, f ![a, b, c] := by
  simp only [sum_fun_succ]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_unique]
  exact congrArg f (funext fun i => by fin_cases i <;> rfl)

/-- **The marginal of two slots** `k` and `l`: the mass of the arrangements with atom `a` in slot
`k` and atom `b` in slot `l`. -/
def pairMarginal {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (p : (ι → α) → ℝ) (k l : ι) (a b : α) : ℝ :=
  ∑ y, if y k = a ∧ y l = b then p y else 0

/-- A sum of an indicator law over an event counts the tuples. -/
theorem sum_ite_ite_eq_card {β : Type*} [Fintype β] (C P : β → Prop) [DecidablePred C]
    [DecidablePred P] (c : ℝ) :
    ∑ y, (if C y then (if P y then c else 0) else 0) =
      (univ.filter fun y => C y ∧ P y).card * c := by
  simp only [← ite_and]
  rw [← sum_filter, sum_const, nsmul_eq_mul]

/-! ### The mirror on binary slots -/

/-- **The even-parity law** `D` on three binary slots: uniform on the tuples with an even number
of ones. -/
noncomputable def evenParityLaw (y : Fin 3 → Fin 2) : ℝ := if y 0 + y 1 + y 2 = 0 then 1 / 4 else 0

/-- **The odd-parity law** `Q`: uniform on the tuples with an odd number of ones. It is the
mirror of `D`. -/
noncomputable def oddParityLaw (y : Fin 3 → Fin 2) : ℝ := if y 0 + y 1 + y 2 = 1 then 1 / 4 else 0

/-- Both parity laws are probability laws. -/
theorem parity_sum : ∑ y, evenParityLaw y = 1 ∧ ∑ y, oddParityLaw y = 1 := by
  simp only [evenParityLaw, oddParityLaw, sum_fun_three, Fin.sum_univ_two]
  norm_num

/-- Both parity laws are nonnegative. -/
theorem parity_nonneg (y : Fin 3 → Fin 2) : 0 ≤ evenParityLaw y ∧ 0 ≤ oddParityLaw y := by
  unfold evenParityLaw oddParityLaw
  constructor <;> split_ifs <;> norm_num

/-- **The two parity laws have the same one-slot marginals**: each atom has mass `1/2` in each
slot. -/
theorem parity_slotMarginal (k : Fin 3) (a : Fin 2) :
    slotMarginal evenParityLaw k a = 1 / 2 ∧ slotMarginal oddParityLaw k a = 1 / 2 := by
  have hcard : ∀ (r : Fin 2) (k : Fin 3) (a : Fin 2),
      (univ.filter fun y : Fin 3 → Fin 2 => y k = a ∧ y 0 + y 1 + y 2 = r).card = 2 := by
    decide
  simp only [slotMarginal, evenParityLaw, oddParityLaw, sum_ite_ite_eq_card, hcard]
  norm_num

/-- **The two parity laws have the same two-slot marginals**: each pair of atoms has mass `1/4`
in each pair of distinct slots. -/
theorem parity_pairMarginal {k l : Fin 3} (hkl : k ≠ l) (a b : Fin 2) :
    pairMarginal evenParityLaw k l a b = 1 / 4 ∧ pairMarginal oddParityLaw k l a b = 1 / 4 := by
  have hcard : ∀ (r : Fin 2) (k l : Fin 3), k ≠ l → ∀ a b : Fin 2,
      (univ.filter fun y : Fin 3 → Fin 2 =>
        (y k = a ∧ y l = b) ∧ y 0 + y 1 + y 2 = r).card = 1 := by
    decide
  simp only [pairMarginal, evenParityLaw, oddParityLaw, sum_ite_ite_eq_card, hcard _ _ _ hkl]
  norm_num

/-- **The two parity laws have disjoint supports.** No tuple has mass under both. -/
theorem parity_disjoint (y : Fin 3 → Fin 2) : evenParityLaw y * oddParityLaw y = 0 := by
  unfold evenParityLaw oddParityLaw
  split_ifs with h0 h1
  · exact absurd (h0.symm.trans h1) (by decide)
  all_goals norm_num

/-- **The three-way central moments are mirrors.** Reading each slot as its atom `0` or `1`, the
joint central moment of the three slots is `-1/8` under `D` and `1/8` under `Q`. The pairwise
central moments are equal, because the two-slot marginals are. -/
theorem parity_slotCentralMoment :
    slotCentralMoment evenParityLaw univ (fun _ a => (a : ℝ)) = -1 / 8 ∧
      slotCentralMoment oddParityLaw univ (fun _ a => (a : ℝ)) = 1 / 8 := by
  have hmean : ∀ k, slotMean evenParityLaw k (fun a : Fin 2 => (a : ℝ)) = 1 / 2 ∧
      slotMean oddParityLaw k (fun a : Fin 2 => (a : ℝ)) = 1 / 2 := fun k => by
    simp only [slotMean, Fin.sum_univ_two, (parity_slotMarginal k _).1,
      (parity_slotMarginal k _).2]
    norm_num
  simp only [slotCentralMoment, fun k => (hmean k).1, fun k => (hmean k).2, Fin.prod_univ_three,
    sum_fun_three, Fin.sum_univ_two, evenParityLaw, oddParityLaw]
  norm_num

/-- **Every law with the parity laws' two-slot marginals lies on the line through `D` and `Q`.**
If `q` gives mass `1/4` to each pair of atoms in each pair of distinct slots, then
`q = s D + (1 - s) Q` with `s = 4 q(0, 0, 0)`. In binary slots the dominant law has one
alternative with the same lower marginals: its mirror. -/
theorem parity_line (q : (Fin 3 → Fin 2) → ℝ)
    (hq : ∀ k l : Fin 3, k ≠ l → ∀ a b : Fin 2, pairMarginal q k l a b = 1 / 4)
    (y : Fin 3 → Fin 2) :
    q y = 4 * q ![0, 0, 0] * evenParityLaw y + (1 - 4 * q ![0, 0, 0]) * oddParityLaw y := by
  have h01 := fun a b => hq 0 1 (by decide) a b
  have h02 := fun a b => hq 0 2 (by decide) a b
  have h12 := fun a b => hq 1 2 (by decide) a b
  simp only [pairMarginal, sum_fun_three, Fin.sum_univ_two] at h01 h02 h12
  have e1 := h01 0 0; have e2 := h01 0 1; have e3 := h01 1 0; have e4 := h01 1 1
  have e5 := h02 0 0; have e6 := h02 0 1; have e7 := h02 1 0; have e8 := h02 1 1
  have e9 := h12 0 0; have e10 := h12 0 1; have e11 := h12 1 0; have e12 := h12 1 1
  simp at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, y = ![a, b, c] :=
    ⟨y 0, y 1, y 2, funext fun i => by fin_cases i <;> rfl⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [evenParityLaw, oddParityLaw] <;> linarith

/-- **Recombination reaches an arrangement that the archive never shows.** The odd tuple
`(1, 0, 0)` has mass `0` under the even law, and so under every tilt of it. The factorized fit of
the even law is uniform and gives it mass `1/8`. Every tilt of the factorized fit gives it
positive mass, and so does slot resampling at any keep rate `ρ < 1`. -/
theorem parity_tilt_unseen (r : (Fin 3 → Fin 2) → ℝ) (t : ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) :
    evenParityLaw ![1, 0, 0] = 0 ∧ Bridges.tilt evenParityLaw r t ![1, 0, 0] = 0 ∧
      factorizedLaw evenParityLaw ![1, 0, 0] = 1 / 8 ∧
        0 < Bridges.tilt (factorizedLaw evenParityLaw) r t ![1, 0, 0] ∧
          0 < slotResample ρ evenParityLaw ![1, 0, 0] := by
  have hzero : evenParityLaw ![1, 0, 0] = 0 := by simp [evenParityLaw]
  have hmarg : ∀ k, 0 < slotMarginal evenParityLaw k (![1, 0, 0] k) := fun k => by
    rw [(parity_slotMarginal k _).1]; norm_num
  refine ⟨hzero, Bridges.tilt_eq_zero_of_eq_zero hzero, ?_, ?_, ?_⟩
  · simp only [factorizedLaw, Fin.prod_univ_three, (parity_slotMarginal _ _).1]
    norm_num
  · exact tilt_factorized_pos parity_sum.1 (fun y => (parity_nonneg y).1) r t hmarg
  · exact slotResample_pos parity_sum.1 (fun y => (parity_nonneg y).1) hρ0 hρ1 hmarg

/-! ### The recode on three atoms per slot -/

/-- **The class law** `Q_r` on three slots with atoms `{0, 1, 2}`: uniform on the nine tuples with
`y₀ + y₁ + y₂ = r (mod 3)`. The dominant law is `D = Q_0`. -/
noncomputable def classLaw (r : Fin 3) (y : Fin 3 → Fin 3) : ℝ :=
  if y 0 + y 1 + y 2 = r then 1 / 9 else 0

/-- **The mirror law**: uniform on the eighteen tuples outside the support of `D`. -/
noncomputable def mirrorLaw (y : Fin 3 → Fin 3) : ℝ := if y 0 + y 1 + y 2 ≠ 0 then 1 / 18 else 0

/-- **The recode of slot `0`**: read the first slot through the shift `y₀ ↦ y₀ + 1`. The
dictionary is unchanged. -/
def recodeSlot (y : Fin 3 → Fin 3) : Fin 3 → Fin 3 := Function.update y 0 (y 0 + 1)

/-- The recode is one-to-one. -/
theorem recodeSlot_injective : Function.Injective recodeSlot := by
  intro y y' h
  funext i
  have hi := congrFun h i
  by_cases h0 : i = 0
  · subst h0
    simpa [recodeSlot] using hi
  · simpa [recodeSlot, Function.update_of_ne h0] using hi

/-- **The recode moves `Q_r` to `Q_{r+1}`**: `Q_{r+1}(recode y) = Q_r(y)`. In particular the
recoded dominant law is `Q_1`. -/
theorem classLaw_recode (r : Fin 3) (y : Fin 3 → Fin 3) :
    classLaw (r + 1) (recodeSlot y) = classLaw r y := by
  have hsum : recodeSlot y 0 + recodeSlot y 1 + recodeSlot y 2 = y 0 + y 1 + y 2 + 1 := by
    simp only [recodeSlot, Function.update_self,
      Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide),
      Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide)]
    abel
  simp only [classLaw, hsum, add_left_inj]

/-- **Every class law has uniform one-slot marginals**: each atom has mass `1/3` in each slot. -/
theorem classLaw_slotMarginal (r k a : Fin 3) : slotMarginal (classLaw r) k a = 1 / 3 := by
  have hcard : ∀ r k a : Fin 3,
      (univ.filter fun y : Fin 3 → Fin 3 => y k = a ∧ y 0 + y 1 + y 2 = r).card = 3 := by
    decide
  simp only [slotMarginal, classLaw, sum_ite_ite_eq_card, hcard]
  norm_num

/-- **Every class law has uniform two-slot marginals**: each pair of atoms has mass `1/9` in each
pair of distinct slots. So `D`, `Q₁` and `Q₂` share every marginal below the top order. -/
theorem classLaw_pairMarginal (r : Fin 3) {k l : Fin 3} (hkl : k ≠ l) (a b : Fin 3) :
    pairMarginal (classLaw r) k l a b = 1 / 9 := by
  have hcard : ∀ r k l : Fin 3, k ≠ l → ∀ a b : Fin 3,
      (univ.filter fun y : Fin 3 → Fin 3 =>
        (y k = a ∧ y l = b) ∧ y 0 + y 1 + y 2 = r).card = 1 := by
    decide
  simp only [pairMarginal, classLaw, sum_ite_ite_eq_card, hcard _ _ _ hkl]
  norm_num

/-- **The mirror law shares the marginals too**: each atom has mass `1/3` in each slot, and each
pair of atoms has mass `1/9` in each pair of distinct slots. -/
theorem mirrorLaw_marginals (k a : Fin 3) {l : Fin 3} (hkl : k ≠ l) (b : Fin 3) :
    slotMarginal mirrorLaw k a = 1 / 3 ∧ pairMarginal mirrorLaw k l a b = 1 / 9 := by
  have hone : ∀ k a : Fin 3,
      (univ.filter fun y : Fin 3 → Fin 3 => y k = a ∧ y 0 + y 1 + y 2 ≠ 0).card = 6 := by
    decide
  have htwo : ∀ k l : Fin 3, k ≠ l → ∀ a b : Fin 3,
      (univ.filter fun y : Fin 3 → Fin 3 =>
        (y k = a ∧ y l = b) ∧ y 0 + y 1 + y 2 ≠ 0).card = 2 := by
    decide
  simp only [slotMarginal, pairMarginal, mirrorLaw, sum_ite_ite_eq_card, hone, htwo _ _ hkl]
  norm_num

/-- **The inner product of three-way interactions** under the uniform law on `{0, 1, 2}³`. For a
law `q` with uniform one- and two-slot marginals, the density ratio minus one, `27 q - 1`, has no
part of order below three, so it is the three-way interaction of `q`. -/
noncomputable def interactionInner (q q' : (Fin 3 → Fin 3) → ℝ) : ℝ :=
  (∑ y, (27 * q y - 1) * (27 * q' y - 1)) / 27

/-- A sum of a function of the class `y₀ + y₁ + y₂` is nine times the sum over classes. -/
theorem sum_class (F : Fin 3 → ℝ) :
    ∑ y : Fin 3 → Fin 3, F (y 0 + y 1 + y 2) = 9 * ∑ r, F r := by
  have hcard : ∀ r : Fin 3,
      (univ.filter fun y : Fin 3 → Fin 3 => y 0 + y 1 + y 2 = r).card = 9 := by
    decide
  rw [← sum_fiberwise univ (fun y : Fin 3 → Fin 3 => y 0 + y 1 + y 2), mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_congr rfl fun y hy => by rw [(mem_filter.1 hy).2], sum_const, hcard, nsmul_eq_mul]
  norm_num

/-- **The recode keeps the interaction energy**: `‖h_D‖² = ‖h_{Q₁}‖² = 2`. -/
theorem recode_interaction_energy :
    interactionInner (classLaw 0) (classLaw 0) = 2 ∧
      interactionInner (classLaw 1) (classLaw 1) = 2 := by
  constructor
  · have h := sum_class fun s =>
      (27 * (if s = 0 then (1 : ℝ) / 9 else 0) - 1) * (27 * (if s = 0 then 1 / 9 else 0) - 1)
    simp only [interactionInner, classLaw, h, Fin.sum_univ_three]
    norm_num
  · have h := sum_class fun s =>
      (27 * (if s = 1 then (1 : ℝ) / 9 else 0) - 1) * (27 * (if s = 1 then 1 / 9 else 0) - 1)
    simp only [interactionInner, classLaw, h, Fin.sum_univ_three]
    norm_num

/-- **The recode rotates the interaction**: `⟨h_D, h_{Q₁}⟩ = -1 = -½ ‖h_D‖²`, so the cosine is
`-1/2`. The part of `h_{Q₁}` orthogonal to `h_D` has energy `2 - 1/2 = 3/2`. -/
theorem recode_interaction_cos :
    interactionInner (classLaw 0) (classLaw 1) = -1 ∧
      interactionInner (classLaw 0) (classLaw 1) / interactionInner (classLaw 0) (classLaw 0) =
        -1 / 2 ∧
      interactionInner (classLaw 1) (classLaw 1) -
          interactionInner (classLaw 0) (classLaw 1) ^ 2 /
            interactionInner (classLaw 0) (classLaw 0) = 3 / 2 := by
  have h01 : interactionInner (classLaw 0) (classLaw 1) = -1 := by
    have h := sum_class fun s =>
      (27 * (if s = 0 then (1 : ℝ) / 9 else 0) - 1) * (27 * (if s = 1 then 1 / 9 else 0) - 1)
    simp only [interactionInner, classLaw, h, Fin.sum_univ_three]
    norm_num
  rw [h01, recode_interaction_energy.1, recode_interaction_energy.2]
  norm_num

/-- **The mirror inverts the interaction**: `⟨h_D, h_M⟩ = -1` and `‖h_M‖² = 1/2`, so
`h_M = -h_D / 2` has cosine `-1` with `h_D`. -/
theorem mirror_interaction_cos :
    interactionInner (classLaw 0) mirrorLaw = -1 ∧ interactionInner mirrorLaw mirrorLaw = 1 / 2 ∧
      interactionInner (classLaw 0) mirrorLaw ^ 2 =
        interactionInner (classLaw 0) (classLaw 0) * interactionInner mirrorLaw mirrorLaw := by
  have hDM : interactionInner (classLaw 0) mirrorLaw = -1 := by
    have h := sum_class fun s =>
      (27 * (if s = 0 then (1 : ℝ) / 9 else 0) - 1) * (27 * (if s ≠ 0 then 1 / 18 else 0) - 1)
    simp only [interactionInner, classLaw, mirrorLaw, h, Fin.sum_univ_three]
    norm_num
  have hMM : interactionInner mirrorLaw mirrorLaw = 1 / 2 := by
    have h := sum_class fun s =>
      (27 * (if s ≠ 0 then (1 : ℝ) / 18 else 0) - 1) * (27 * (if s ≠ 0 then 1 / 18 else 0) - 1)
    simp only [interactionInner, mirrorLaw, h, Fin.sum_univ_three]
    norm_num
  refine ⟨hDM, hMM, ?_⟩
  rw [hDM, hMM, recode_interaction_energy.1]
  norm_num

/-! ### Sanity checks -/

/-- **Sanity check for `ArrangementRefit`.** Its hypotheses hold in a non-degenerate case, where
the statistics are not zero. With `m = 3` draws, the law `(1/2, 0, 0, 1/2)` on the four tuples
`00, 01, 10, 11` has total mass `1` and slot covariance `1/4`. The law `(1/4, 3/4)` on two names
has a nonzero third central moment `3/32` for the indicator of the first name. The refit
eigenvalues are `λ_2 = 2/3` and `λ_3 = 2/9`. -/
theorem arrangementRefit_hypotheses :
    (0 : ℕ) < 3 ∧ ∑ i, ![(1 : ℝ) / 2, 0, 0, 1 / 2] i = 1 ∧
      centralCov ![(1 : ℝ) / 2, 0, 0, 1 / 2] ![0, 0, 1, 1] ![0, 1, 0, 1] = 1 / 4 ∧
      ∑ i, ![(1 : ℝ) / 4, 3 / 4] i = 1 ∧
      centralMoment3 ![(1 : ℝ) / 4, 3 / 4] ![1, 0] ![1, 0] ![1, 0] = 3 / 32 ∧
      refitEigenvalue 3 2 = 2 / 3 ∧ refitEigenvalue 3 3 = 2 / 9 := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_four]; norm_num
  · simp [centralCov, lawMean, Fin.sum_univ_four]; norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · simp [centralMoment3, lawMean, Fin.sum_univ_two]; norm_num
  · rw [refitEigenvalue_eq_prod (by norm_num)]; norm_num [prod_range_succ]
  · rw [refitEigenvalue_eq_prod (by norm_num)]; norm_num [prod_range_succ]

/-- **Sanity check for `ArrangementSlots`.** Its hypotheses hold in a non-degenerate case. The
even-parity law is a nonnegative law of total mass `1`, its three-way central moment is `-1/8`,
not zero, and slot resampling at `ρ = 1/2` scales it to `-1/64`. -/
theorem arrangementSlots_hypotheses :
    ∑ y, evenParityLaw y = 1 ∧ (∀ y, 0 ≤ evenParityLaw y) ∧
      slotCentralMoment (slotResample (1 / 2) evenParityLaw) univ (fun _ a => (a : ℝ)) =
        -1 / 64 := by
  refine ⟨parity_sum.1, fun y => (parity_nonneg y).1, ?_⟩
  rw [slotCentralMoment_slotResample parity_sum.1, parity_slotCentralMoment.1, card_univ,
    Fintype.card_fin]
  norm_num

end LeanInterp.SpectralHomogenization
