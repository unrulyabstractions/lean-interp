import LeanInterp.Bridges.HomogenizationTilt
import LeanInterp.Homogenization.PopulationsGroup

/-!
# Laws on slots: recombination, factorized fits and pooled laws

An **arrangement** fills `K` slots with atoms from a shared dictionary `α`: it is a tuple
`y : ι → α`. A law `p` on arrangements has a **slot marginal** `p_k` for each slot. Two laws can
share every component and every slot marginal and still arrange the components differently. This
file studies three operations on such laws.

* **Slot resampling** `R_ρ` keeps each slot of a drawn arrangement with chance `ρ` and otherwise
  redraws it from its own marginal, independently across slots. It is an idealized recombination
  of many parents. It keeps every slot marginal (`slotMarginal_slotResample`). It multiplies the
  joint central moment of any set `S` of distinct slots by `ρ^|S|`
  (`slotCentralMoment_slotResample`), and so the joint cumulant of four distinct slots by `ρ⁴`
  (`slotCumulant4_slotResample`). This is the noise operator of Bonami and Beckner, read on laws
  (`sum_slotResample_mul_prod`).
* **Recombination reaches unseen arrangements of seen atoms.** For `ρ < 1`, every arrangement whose
  atoms all have positive marginal mass gets positive mass (`slotResample_pos`), even when it had
  mass `0` before. No arrangement that uses an unseen atom gets mass (`slotResample_eq_zero`). The
  **factorized fit**, the product of the marginals, is the case `ρ = 0`
  (`slotResample_zero`). Its support is exactly the product of the marginal supports
  (`factorizedLaw_pos_iff`). A tilt can never create support (`tilt_eq_zero_of_eq_zero`), so a tilt
  of the joint law reaches no unseen arrangement, while a tilt of the factorized fit reaches all of
  them (`tilt_factorized_pos`).
* **Pooling manufactures arrangement.** A mixture of two product laws carries covariance between
  two slots, `w(1 - w)(U_k - V_k)(U_l - V_l)`, though neither component carries any
  (`slotCentralMoment_pair_mixture`). A law that pools regions can carry an arrangement that no
  region carries.

## Main declarations

* `slotMarginal`, `slotMean`, `slotResample`, `slotCentralMoment`, `slotCumulant4`,
  `factorizedLaw`, `prodLaw`.
* `sum_slotResample_mul_prod`: the noise-operator formula.
* `slotMarginal_slotResample`, `slotCentralMoment_slotResample`, `slotCumulant4_slotResample`.
* `slotResample_ge`, `slotResample_pos`, `slotResample_eq_zero`, `slotResample_zero`,
  `factorizedLaw_pos_iff`, `tilt_factorized_pos`.
* `slotCentralMoment_pair_mixture`: pooling creates covariance.
-/

namespace LeanInterp.SpectralHomogenization

open Finset LeanInterp LeanInterp.Homogenization

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-! ### Slot marginals -/

/-- **The marginal of slot `k`**: the mass of the arrangements whose slot `k` holds atom `a`. -/
def slotMarginal (p : (ι → α) → ℝ) (k : ι) (a : α) : ℝ := ∑ y, if y k = a then p y else 0

/-- **The mean of a function of slot `k`** under the slot marginal: `∑ₐ p_k(a) φ(a)`. -/
def slotMean (p : (ι → α) → ℝ) (k : ι) (φ : α → ℝ) : ℝ := ∑ a, slotMarginal p k a * φ a

/-- The slot mean is the mean of `φ(y_k)` under the joint law. -/
theorem slotMean_eq (p : (ι → α) → ℝ) (k : ι) (φ : α → ℝ) :
    slotMean p k φ = ∑ y, p y * φ (y k) := by
  simp only [slotMean, slotMarginal, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]

/-- A slot marginal has the total mass of the joint law. -/
theorem sum_slotMarginal (p : (ι → α) → ℝ) (k : ι) : ∑ a, slotMarginal p k a = ∑ y, p y := by
  have h := slotMean_eq p k fun _ => 1
  simpa [slotMean] using h

/-- Shifting a function by a constant shifts its slot mean by the same constant, under total
mass `1`. -/
theorem slotMean_sub_const {p : (ι → α) → ℝ} (hp : ∑ y, p y = 1) (k : ι) (φ : α → ℝ) (c : ℝ) :
    slotMean p k (fun a => φ a - c) = slotMean p k φ - c := by
  simp only [slotMean, mul_sub, sum_sub_distrib, ← sum_mul, sum_slotMarginal, hp, one_mul]

/-! ### Slot resampling -/

/-- **Slot resampling** with keep rate `ρ`. Draw an arrangement `y'` from `p`. For each slot
independently, keep `y'_k` with chance `ρ`, or redraw the slot from its own marginal `p_k` with
chance `1 - ρ`. Expanding the product over slots gives the mixture
`∑_J ρ^|J| (1 - ρ)^{K - |J|} p_J ⊗ ∏_{k ∉ J} p_k` over the sets `J` of kept slots. It is an
idealized recombination of many parents. -/
def slotResample (ρ : ℝ) (p : (ι → α) → ℝ) (y : ι → α) : ℝ :=
  ∑ y', p y' * ∏ k, (ρ * (if y k = y' k then 1 else 0) + (1 - ρ) * slotMarginal p k (y k))

/-- **The noise-operator formula.** The mean of a product of slot functions under `R_ρ p` is the
mean under `p` of the product of `ρ φ_k(y_k) + (1 - ρ) E_{p_k} φ_k`. -/
theorem sum_slotResample_mul_prod (ρ : ℝ) (p : (ι → α) → ℝ) (φ : ι → α → ℝ) :
    ∑ y, slotResample ρ p y * ∏ k, φ k (y k) =
      ∑ y', p y' * ∏ k, (ρ * φ k (y' k) + (1 - ρ) * slotMean p k (φ k)) := by
  have hslot : ∀ y' : ι → α, ∑ y : ι → α,
      (∏ k, (ρ * (if y k = y' k then 1 else 0) + (1 - ρ) * slotMarginal p k (y k))) *
        ∏ k, φ k (y k) = ∏ k, (ρ * φ k (y' k) + (1 - ρ) * slotMean p k (φ k)) := fun y' => by
    refine (sum_prod_mul_prod (fun k b => ρ * (if b = y' k then 1 else 0) +
      (1 - ρ) * slotMarginal p k b) φ).trans (prod_congr rfl fun k _ => ?_)
    simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, ↓reduceIte, slotMean]
  simp only [slotResample, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, hslot]

/-- **Resampling keeps every slot marginal.** -/
theorem slotMarginal_slotResample {p : (ι → α) → ℝ} (hp : ∑ y, p y = 1) (ρ : ℝ) (k : ι)
    (a : α) : slotMarginal (slotResample ρ p) k a = slotMarginal p k a := by
  set φ : ι → α → ℝ := fun j b => if j = k then (if b = a then 1 else 0) else 1 with hφ
  have hread : ∀ q : (ι → α) → ℝ, slotMarginal q k a = ∑ y, q y * ∏ j, φ j (y j) := fun q => by
    refine sum_congr rfl fun y _ => ?_
    rw [prod_eq_single k (fun j _ hj => by simp [hφ, hj]) (by simp)]
    simp [hφ]
  have hfactor : ∀ y' : ι → α,
      ∏ j, (ρ * φ j (y' j) + (1 - ρ) * slotMean p j (φ j)) =
        ρ * (if y' k = a then 1 else 0) + (1 - ρ) * slotMarginal p k a := fun y' => by
    rw [prod_eq_single k]
    · simp [hφ, slotMean]
    · intro j _ hj
      simp only [hφ, hj, ↓reduceIte, slotMean, mul_one, sum_slotMarginal, hp]
      ring
    · simp
  have hkeep : ∑ y', p y' * (ρ * (if y' k = a then 1 else 0)) = ρ * slotMarginal p k a := by
    rw [slotMarginal, mul_sum]
    exact sum_congr rfl fun y' _ => by split_ifs <;> ring
  have hredraw : ∑ y', p y' * ((1 - ρ) * slotMarginal p k a) = (1 - ρ) * slotMarginal p k a := by
    rw [← sum_mul, hp, one_mul]
  rw [hread, sum_slotResample_mul_prod, sum_congr rfl fun y' _ => by rw [hfactor y'], ]
  simp only [mul_add, sum_add_distrib, hkeep, hredraw]
  ring

/-- Resampling keeps every slot mean. -/
theorem slotMean_slotResample {p : (ι → α) → ℝ} (hp : ∑ y, p y = 1) (ρ : ℝ) (k : ι)
    (φ : α → ℝ) : slotMean (slotResample ρ p) k φ = slotMean p k φ := by
  simp only [slotMean, slotMarginal_slotResample hp]

/-! ### Joint central moments of slots -/

/-- **The joint central moment of the slots in `S`**, with a function `φ_k` read in each slot:
`E_p ∏_{k ∈ S} (φ_k(y_k) - E_{p_k} φ_k)`. For `|S| ≤ 3` it is the joint cumulant of the slots:
the part of the arrangement that no smaller set of slots carries. -/
def slotCentralMoment (p : (ι → α) → ℝ) (S : Finset ι) (φ : ι → α → ℝ) : ℝ :=
  ∑ y, p y * ∏ k ∈ S, (φ k (y k) - slotMean p k (φ k))

/-- **Resampling scales the joint central moment of `S` by `ρ^|S|`**, at every order. A slot
outside `S` contributes `ρ + (1 - ρ) = 1`. A slot in `S` that is redrawn contributes a centred
mean, `0`. So only the draws that keep every slot of `S` count, with chance `ρ^|S|`. -/
theorem slotCentralMoment_slotResample {p : (ι → α) → ℝ} (hp : ∑ y, p y = 1) (ρ : ℝ)
    (S : Finset ι) (φ : ι → α → ℝ) :
    slotCentralMoment (slotResample ρ p) S φ = ρ ^ S.card * slotCentralMoment p S φ := by
  set ψ : ι → α → ℝ := fun k a => if k ∈ S then φ k a - slotMean p k (φ k) else 1 with hψ
  have hread : ∀ q : (ι → α) → ℝ, ∑ y, q y * ∏ k ∈ S, (φ k (y k) - slotMean p k (φ k)) =
      ∑ y, q y * ∏ k, ψ k (y k) := fun q => by
    refine sum_congr rfl fun y _ => ?_
    rw [hψ, prod_ite_mem univ S, univ_inter]
  have hcentred : ∀ k, slotMean p k (fun a => φ k a - slotMean p k (φ k)) = 0 := fun k => by
    rw [slotMean_sub_const hp, sub_self]
  have hone : ∀ k, slotMean p k (fun _ => (1 : ℝ)) = 1 := fun k => by
    simp only [slotMean, mul_one, sum_slotMarginal, hp]
  have hfactor : ∀ y' : ι → α,
      ∏ k, (ρ * ψ k (y' k) + (1 - ρ) * slotMean p k (ψ k)) =
        ρ ^ S.card * ∏ k ∈ S, (φ k (y' k) - slotMean p k (φ k)) := fun y' => by
    have hk : ∀ k, ρ * ψ k (y' k) + (1 - ρ) * slotMean p k (ψ k) =
        if k ∈ S then ρ * (φ k (y' k) - slotMean p k (φ k)) else 1 := fun k => by
      by_cases hkS : k ∈ S
      · simp only [hψ, hkS, ↓reduceIte, hcentred, mul_zero, add_zero]
      · simp only [hψ, hkS, ↓reduceIte, hone]
        ring
    simp only [hk, prod_ite_mem univ S, univ_inter, prod_mul_distrib, prod_const]
  have hmean : ∀ k, slotMean (slotResample ρ p) k (φ k) = slotMean p k (φ k) := fun k =>
    slotMean_slotResample hp ρ k (φ k)
  simp only [slotCentralMoment, hmean]
  rw [hread, sum_slotResample_mul_prod, mul_sum]
  exact sum_congr rfl fun y' _ => by rw [hfactor y']; ring

/-- **The joint cumulant of four distinct slots** `κ(0), …, κ(3)`: the four-slot central moment
minus the three products of two-slot covariances. It is the part of the arrangement that no
smaller set of slots carries. -/
def slotCumulant4 (p : (ι → α) → ℝ) (κ : Fin 4 → ι) (φ : ι → α → ℝ) : ℝ :=
  slotCentralMoment p (univ.image κ) φ -
    (slotCentralMoment p {κ 0, κ 1} φ * slotCentralMoment p {κ 2, κ 3} φ +
      slotCentralMoment p {κ 0, κ 2} φ * slotCentralMoment p {κ 1, κ 3} φ +
        slotCentralMoment p {κ 0, κ 3} φ * slotCentralMoment p {κ 1, κ 2} φ)

/-- **Resampling scales the four-slot cumulant by `ρ⁴`.** The four-slot moment scales by `ρ⁴`
and each product of two covariances by `ρ² ρ²`. So the rate of recombination is `ρ^|S|` at order
four too. -/
theorem slotCumulant4_slotResample {p : (ι → α) → ℝ} (hp : ∑ y, p y = 1) (ρ : ℝ)
    {κ : Fin 4 → ι} (hκ : Function.Injective κ) (φ : ι → α → ℝ) :
    slotCumulant4 (slotResample ρ p) κ φ = ρ ^ 4 * slotCumulant4 p κ φ := by
  have hpair : ∀ i j : Fin 4, i ≠ j → ({κ i, κ j} : Finset ι).card = 2 := fun i j hij =>
    card_pair (hκ.ne hij)
  have hall : (univ.image κ).card = 4 := by
    rw [card_image_of_injective _ hκ, card_univ, Fintype.card_fin]
  simp only [slotCumulant4, slotCentralMoment_slotResample hp, hall,
    hpair 0 1 (by decide), hpair 2 3 (by decide), hpair 0 2 (by decide), hpair 1 3 (by decide),
    hpair 0 3 (by decide), hpair 1 2 (by decide)]
  ring

/-! ### Support: recombination stays within known atoms -/

/-- Resampling a nonnegative law with `0 ≤ ρ ≤ 1` gives a nonnegative law. -/
theorem slotResample_nonneg {p : (ι → α) → ℝ} (hp0 : ∀ y, 0 ≤ p y) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (y : ι → α) : 0 ≤ slotResample ρ p y := by
  have hmarg : ∀ k a, 0 ≤ slotMarginal p k a := fun k a =>
    sum_nonneg fun y _ => by split_ifs <;> simp [hp0]
  refine sum_nonneg fun y' _ => mul_nonneg (hp0 y') (prod_nonneg fun k _ => ?_)
  have h1 : 0 ≤ 1 - ρ := by linarith
  have := hmarg k (y k)
  split_ifs <;> positivity

/-- **Recombination gives mass to every arrangement of seen atoms**:
`R_ρ p(y) ≥ (1 - ρ)^K ∏_k p_k(y_k)`. -/
theorem slotResample_ge {p : (ι → α) → ℝ} (hp : ∑ y, p y = 1) (hp0 : ∀ y, 0 ≤ p y) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (y : ι → α) :
    (1 - ρ) ^ Fintype.card ι * ∏ k, slotMarginal p k (y k) ≤ slotResample ρ p y := by
  have hmarg : ∀ k a, 0 ≤ slotMarginal p k a := fun k a =>
    sum_nonneg fun y _ => by split_ifs <;> simp [hp0]
  have h1 : 0 ≤ 1 - ρ := by linarith
  have hbound : ∀ y' : ι → α, (1 - ρ) ^ Fintype.card ι * ∏ k, slotMarginal p k (y k) ≤
      ∏ k, (ρ * (if y k = y' k then 1 else 0) + (1 - ρ) * slotMarginal p k (y k)) := fun y' => by
    rw [← card_univ, ← prod_const, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun k _ => mul_nonneg h1 (hmarg k (y k))) fun k _ => ?_
    have : 0 ≤ ρ * (if y k = y' k then (1 : ℝ) else 0) := by split_ifs <;> simp [hρ0]
    linarith
  calc (1 - ρ) ^ Fintype.card ι * ∏ k, slotMarginal p k (y k)
      = ∑ y', p y' * ((1 - ρ) ^ Fintype.card ι * ∏ k, slotMarginal p k (y k)) := by
        rw [← sum_mul, hp, one_mul]
    _ ≤ slotResample ρ p y :=
        sum_le_sum fun y' _ => mul_le_mul_of_nonneg_left (hbound y') (hp0 y')

/-- **Recombination reaches every arrangement of seen atoms** when `ρ < 1`: if each atom of `y`
has positive marginal mass, then `R_ρ p(y) > 0`, even if `p(y) = 0`. -/
theorem slotResample_pos {p : (ι → α) → ℝ} (hp : ∑ y, p y = 1) (hp0 : ∀ y, 0 ≤ p y) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {y : ι → α} (hy : ∀ k, 0 < slotMarginal p k (y k)) :
    0 < slotResample ρ p y :=
  lt_of_lt_of_le (mul_pos (pow_pos (by linarith) _) (prod_pos fun k _ => hy k))
    (slotResample_ge hp hp0 hρ0 hρ1.le y)

/-- **Recombination never invents an atom**: if an atom of `y` has marginal mass `0`, then
`R_ρ p(y) = 0`. -/
theorem slotResample_eq_zero {p : (ι → α) → ℝ} (hp : ∑ y, p y = 1) (hp0 : ∀ y, 0 ≤ p y)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {y : ι → α} {k : ι} (hk : slotMarginal p k (y k) = 0) :
    slotResample ρ p y = 0 := by
  have hzero : slotMarginal (slotResample ρ p) k (y k) = 0 := by
    rw [slotMarginal_slotResample hp, hk]
  have hnn : ∀ y', 0 ≤ if y' k = y k then slotResample ρ p y' else 0 := fun y' => by
    split_ifs
    · exact slotResample_nonneg hp0 hρ0 hρ1 y'
    · exact le_rfl
  have hy := (sum_eq_zero_iff_of_nonneg fun y' _ => hnn y').1 hzero y (mem_univ y)
  simpa using hy

/-- **The factorized fit**: the product of the slot marginals, `∏_k p_k(y_k)`. It keeps every
component and forgets every arrangement. -/
def factorizedLaw (p : (ι → α) → ℝ) (y : ι → α) : ℝ := ∏ k, slotMarginal p k (y k)

/-- The factorized fit is slot resampling that keeps no slot, `ρ = 0`. -/
theorem slotResample_zero {p : (ι → α) → ℝ} (hp : ∑ y, p y = 1) :
    slotResample 0 p = factorizedLaw p := by
  funext y
  simp only [slotResample, zero_mul, sub_zero, one_mul, zero_add, factorizedLaw, ← sum_mul, hp]

/-- **The support of the factorized fit is the product of the marginal supports.** -/
theorem factorizedLaw_pos_iff {p : (ι → α) → ℝ} (hp0 : ∀ y, 0 ≤ p y) (y : ι → α) :
    0 < factorizedLaw p y ↔ ∀ k, 0 < slotMarginal p k (y k) := by
  have hmarg : ∀ k a, 0 ≤ slotMarginal p k a := fun k a =>
    sum_nonneg fun y _ => by split_ifs <;> simp [hp0]
  refine ⟨fun h k => ?_, fun h => prod_pos fun k _ => h k⟩
  rcases (hmarg k (y k)).lt_or_eq with hlt | heq
  · exact hlt
  · exact absurd h (by rw [factorizedLaw, prod_eq_zero (mem_univ k) heq.symm]; exact lt_irrefl 0)

/-- **A tilt of the factorized fit reaches every arrangement of seen atoms.** If each atom of
`y` has positive marginal mass, every tilt of the factorized fit gives `y` positive mass. A tilt
of the joint law gives `y` mass `0` whenever `p(y) = 0` (`Bridges.tilt_eq_zero_of_eq_zero`). -/
theorem tilt_factorized_pos {p : (ι → α) → ℝ} (hp : ∑ y, p y = 1) (hp0 : ∀ y, 0 ≤ p y)
    (r : (ι → α) → ℝ) (t : ℝ) {y : ι → α} (hy : ∀ k, 0 < slotMarginal p k (y k)) :
    0 < Bridges.tilt (factorizedLaw p) r t y := by
  have hmarg : ∀ k a, 0 ≤ slotMarginal p k a := fun k a =>
    sum_nonneg fun y _ => by split_ifs <;> simp [hp0]
  have hsum : ∑ y, factorizedLaw p y = 1 := by
    rw [← slotResample_zero hp]
    have h := sum_slotResample_mul_prod 0 p fun _ _ => (1 : ℝ)
    simp only [prod_const_one, mul_one, zero_add, slotMean, sum_slotMarginal, hp, sub_zero,
      prod_const_one] at h
    exact h
  have hprob : IsProbabilityVector (factorizedLaw p) :=
    ⟨fun y => prod_nonneg fun k _ => hmarg k (y k), hsum⟩
  exact Bridges.tilt_pos hprob r t ((factorizedLaw_pos_iff hp0 y).2 hy)

/-! ### Pooling manufactures arrangement -/

/-- **A product law**: each slot drawn independently from its own law `u_k`. It carries no
arrangement. -/
def prodLaw (u : ι → α → ℝ) (y : ι → α) : ℝ := ∏ k, u k (y k)

/-- The two-slot central moment is a covariance: `E[φ_k φ_l] - E φ_k · E φ_l`. -/
theorem slotCentralMoment_pair {p : (ι → α) → ℝ} (hp : ∑ y, p y = 1) {k l : ι} (hkl : k ≠ l)
    (φ : ι → α → ℝ) :
    slotCentralMoment p {k, l} φ =
      ∑ y, p y * (φ k (y k) * φ l (y l)) - slotMean p k (φ k) * slotMean p l (φ l) := by
  have hexp : ∀ y, p y * ((φ k (y k) - slotMean p k (φ k)) * (φ l (y l) - slotMean p l (φ l))) =
      p y * (φ k (y k) * φ l (y l)) - slotMean p l (φ l) * (p y * φ k (y k)) -
        slotMean p k (φ k) * (p y * φ l (y l)) +
          slotMean p k (φ k) * slotMean p l (φ l) * p y := fun y => by ring
  simp only [slotCentralMoment, prod_pair hkl, hexp, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, hp, ← slotMean_eq]
  ring

/-- **Pooling creates covariance.** Mix two product laws `u` and `v` with weight `w`. The
covariance of slots `k ≠ l` is `w(1 - w)(U_k - V_k)(U_l - V_l)`, where `U_k` and `V_k` are the
means of `φ_k` under `u_k` and `v_k`. Neither component carries any covariance. -/
theorem slotCentralMoment_pair_mixture {u v : ι → α → ℝ} (hu : ∀ k, ∑ a, u k a = 1)
    (hv : ∀ k, ∑ a, v k a = 1) (w : ℝ) {k l : ι} (hkl : k ≠ l) (φ : ι → α → ℝ) :
    slotCentralMoment (fun y => w * prodLaw u y + (1 - w) * prodLaw v y) {k, l} φ =
      w * (1 - w) * (∑ a, u k a * φ k a - ∑ a, v k a * φ k a) *
        (∑ a, u l a * φ l a - ∑ a, v l a * φ l a) := by
  have hone : ∀ x : ι → α → ℝ, (∀ k, ∑ a, x k a = 1) → ∑ y, prodLaw x y = 1 := fun x hx => by
    have h := sum_prod_mul_prod x fun _ _ => (1 : ℝ)
    simp only [prod_const_one, mul_one, hx, prod_const_one] at h
    exact h
  have hone' : ∀ x : ι → α → ℝ, (∀ k, ∑ a, x k a = 1) → ∀ j (f : α → ℝ),
      ∑ y, prodLaw x y * f (y j) = ∑ a, x j a * f a := fun x hx j f =>
    sum_prod_eval x hx j f
  have htwo : ∀ x : ι → α → ℝ, (∀ k, ∑ a, x k a = 1) →
      ∑ y, prodLaw x y * (φ k (y k) * φ l (y l)) =
        (∑ a, x k a * φ k a) * ∑ a, x l a * φ l a := fun x hx =>
    sum_prod_eval_two x hx hkl (φ k) (φ l)
  have hsum : ∑ y, (w * prodLaw u y + (1 - w) * prodLaw v y) = 1 := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hone u hu, hone v hv]
    ring
  have hmean : ∀ j, slotMean (fun y => w * prodLaw u y + (1 - w) * prodLaw v y) j (φ j) =
      w * ∑ a, u j a * φ j a + (1 - w) * ∑ a, v j a * φ j a := fun j => by
    rw [slotMean_eq]
    simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum, hone' u hu, hone' v hv]
  rw [slotCentralMoment_pair hsum hkl, hmean, hmean]
  simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum, htwo u hu, htwo v hv]
  ring

end LeanInterp.SpectralHomogenization
