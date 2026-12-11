import LeanInterp.Homogenization.PopulationsDrift
import LeanInterp.Homogenization.PopulationsVariance

/-!
# Conventions from sampling error: the drift law (Rios-Sialer, Appendix B.9.4, Eqs. B.37 to B.39)

The concentration `κ = ∑ᵢ m̄ᵢ²` of the group default measures how close the group is to a
convention. A sampled message adds noise to the listener's move, and the noise pushes `κ` up.
We prove the drift law (Eq. B.37) exactly, one interaction at a time, and its consequences.

* The sampled channel raises the expected concentration by `η² / (b M²) (1 - ∑ᵢ x_{S,i}²)` over
  the soft channel. The bracket is `n E[∂²]` of the speaker under a one-hot characterization.
* With identical agents the drift is `η² (1 - κ) / (b M²)`. The curve of Eq. B.38 solves the
  matching differential equation per round of `M` interactions.
* The sampled channel conserves the group default in expectation: one step of the voter model.
* Eq. B.39: `|Γ_h| < 1` exactly below the critical size `M_c`.
* Pure copying makes the listener one-hot, and a log-odds tilt leaves a one-hot state unchanged.

The diffusion approximation behind Eqs. B.38 and B.39 is out of scope. We prove the exact
statements it starts from.

## Main declarations

* `sampledConcentration`, `drift_law`, `drift_law_average`, `drift_law_oneHot` (Eq. B.37).
* `drift_identical`, `relaxedConcentration`, `hasDerivAt_relaxedConcentration` (Eq. B.38).
* `sampled_groupMean_conserved`.
* `selectionParameter`, `criticalSize`, `abs_selectionParameter_lt_one_iff`,
  `favoredWinApprox` (Eq. B.39).
* `pureCopy_oneHot`, `tiltVec`, `tiltVec_single`.
-/

namespace LeanInterp.Homogenization

open Finset Real

variable {M n : ℕ}

/-! ### Eq. B.37: the drift law -/

/-- The concentration after an update, written through the moved group default. -/
theorem concentration_listenerUpdate (η : ℝ) (x : Fin M → Fin n → ℝ) (L : Fin M)
    (msg : Fin n → ℝ) :
    concentration (listenerUpdate η x L msg) =
      ∑ i, (groupMean x i + η * (msg i - x L i) / M) ^ 2 := by
  simp only [concentration, groupMean_listenerUpdate]

/-- **Expected concentration after a sampled message.** Speaker `S` sends `b` samples to
listener `L`. The weights are those of `b` independent draws from `x S`. -/
noncomputable def sampledConcentration (η : ℝ) (b : ℕ) (x : Fin M → Fin n → ℝ) (S L : Fin M) :
    ℝ :=
  ∑ z : Fin b → Fin n, sampleWeight (x S) z * concentration (listenerUpdate η x L
    (sampledMessage z))

/-- **The drift law, one interaction** (Eq. B.37). For a speaker `S` whose state is a
probability vector and any listener `L`, the expected change of the concentration on the
sampled channel is that of the soft channel plus `η² / (b M²) (1 - ∑ᵢ x_{S,i}²)`. The extra
term is the noise of a message of bandwidth `b`. -/
theorem drift_law (η : ℝ) {b : ℕ} (hb : 0 < b) (x : Fin M → Fin n → ℝ) (S L : Fin M)
    (hS : ∑ i, x S i = 1) :
    sampledConcentration η b x S L - concentration x =
      (concentration (listenerUpdate η x L (x S)) - concentration x) +
        η ^ 2 / (b * (M : ℝ) ^ 2) * (1 - ∑ i, x S i ^ 2) := by
  have hW := sum_sampleWeight (b := b) hS
  set A : Fin n → ℝ := fun i => groupMean x i + η * (x S i - x L i) / M
  have key : ∀ z : Fin b → Fin n, concentration (listenerUpdate η x L (sampledMessage z)) =
      concentration (listenerUpdate η x L (x S)) +
        ∑ i, (2 * A i * (η / M)) * (sampledMessage z i - x S i) +
        (η / M) ^ 2 * ∑ i, (sampledMessage z i - x S i) ^ 2 := fun z => by
    simp only [concentration_listenerUpdate, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp only [A]; ring
  have hlin : ∀ i, ∑ z : Fin b → Fin n, sampleWeight (x S) z * (sampledMessage z i - x S i) =
      0 := fun i => by
    simp only [mul_sub, sum_sub_distrib, sampled_mean hS hb, ← sum_mul, hW, one_mul, sub_self]
  have hmid : ∑ z : Fin b → Fin n, sampleWeight (x S) z *
      ∑ i, (2 * A i * (η / M)) * (sampledMessage z i - x S i) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    have := hlin i
    rw [show ∑ z : Fin b → Fin n, sampleWeight (x S) z * (2 * A i * (η / M) *
        (sampledMessage z i - x S i)) = 2 * A i * (η / M) * ∑ z : Fin b → Fin n,
        sampleWeight (x S) z * (sampledMessage z i - x S i) by
      rw [mul_sum]; exact sum_congr rfl fun z _ => by ring, this, mul_zero]
  have hsq := sampled_sqError (b := b) hS hb
  unfold sampledConcentration
  simp only [key, mul_add, sum_add_distrib, ← sum_mul, hW, one_mul, hmid, add_zero]
  rw [show ∑ z : Fin b → Fin n, sampleWeight (x S) z * ((η / M) ^ 2 *
      ∑ i, (sampledMessage z i - x S i) ^ 2) = (η / M) ^ 2 * ∑ z : Fin b → Fin n,
      sampleWeight (x S) z * ∑ i, (sampledMessage z i - x S i) ^ 2 by
    rw [mul_sum]; exact sum_congr rfl fun z _ => by ring, hsq]
  field_simp
  ring

/-- **The drift law, averaged** (Eq. B.37). For any weights `w` on speaker and listener pairs,
if every state is a probability vector, the expected changes obey the same law with the speaker's
bracket averaged. -/
theorem drift_law_average (η : ℝ) {b : ℕ} (hb : 0 < b) (x : Fin M → Fin n → ℝ)
    (hx : ∀ a, ∑ i, x a i = 1) (w : Fin M → Fin M → ℝ) :
    ∑ S, ∑ L, w S L * (sampledConcentration η b x S L - concentration x) =
      ∑ S, ∑ L, w S L * (concentration (listenerUpdate η x L (x S)) - concentration x) +
        η ^ 2 / (b * (M : ℝ) ^ 2) * ∑ S, ∑ L, w S L * (1 - ∑ i, x S i ^ 2) := by
  simp only [drift_law η hb x _ _ (hx _), mul_add, sum_add_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun S _ => sum_congr rfl fun L _ => by ring

/-- **The bracket of the drift law is `n` times the speaker's squared deviance**
(Appendix B.9.4, through Eq. B.30). Let every agent's state be the default behavior of a
one-hot characterization. Then `1 - ∑ᵢ x_{S,i}² = n E[∂²]` for the speaker, so the group moves
toward one name at a rate proportional to the speaker's own squared deviance. -/
theorem drift_law_oneHot {Y : Type*} [Finite Y] (η : ℝ) {b : ℕ} (hb : 0 < b)
    (P : Fin M → PMF Y) {B : BehaviorCharacterization Y n} (hB : IsOneHot B) (hn : 0 < n)
    (S L : Fin M) :
    sampledConcentration η b (fun a => defaultBehavior (P a) B) S L -
        concentration (fun a => defaultBehavior (P a) B) =
      (concentration (listenerUpdate η (fun a => defaultBehavior (P a) B) L
          (defaultBehavior (P S) B)) - concentration (fun a => defaultBehavior (P a) B)) +
        η ^ 2 / (b * (M : ℝ) ^ 2) * (n * meanSqDeviance (P S) B) := by
  rw [drift_law η hb _ S L (hB.defaultBehavior_isProbabilityVector (P S)).2,
    hB.meanSqDeviance_eq (P S) hn, giniSimpson]

/-- Sanity check for `drift_law_oneHot`: the two-name characterization is one-hot with two
axes. -/
theorem drift_law_oneHot_hypotheses : IsOneHot twoNames ∧ 0 < 2 :=
  ⟨twoNames_isOneHot, by norm_num⟩

/-- A speaker in state `(1/4, 3/4)` and a listener on the first name. -/
noncomputable def driftPair : Fin 2 → Fin 2 → ℝ := ![![1 / 4, 3 / 4], ![1, 0]]

/-- Sanity check for the drift law: with `η = 1/2` and `b = 2`, sampling adds `3/256` to the
expected change of the concentration. -/
theorem drift_law_example :
    (sampledConcentration (1 / 2) 2 driftPair 0 1 - concentration driftPair) -
      (concentration (listenerUpdate (1 / 2) driftPair 1 (driftPair 0)) -
        concentration driftPair) = 3 / 256 := by
  rw [drift_law (1 / 2) (by norm_num) driftPair 0 1 (by norm_num [driftPair, Fin.sum_univ_two])]
  norm_num [driftPair, Fin.sum_univ_two]

/-! ### Identical agents and Eq. B.38 -/

/-- **Identical agents** (Appendix B.9.4). When every agent holds the same probability vector,
the soft channel changes nothing and the sampled channel raises the concentration by
`η² (1 - κ) / (b M²)` in expectation. -/
theorem drift_identical (η : ℝ) {b : ℕ} (hb : 0 < b) (hM : 0 < M) (q : Fin n → ℝ)
    (hq : ∑ i, q i = 1) (S L : Fin M) :
    sampledConcentration η b (fun _ => q) S L - concentration (fun _ : Fin M => q) =
      η ^ 2 / (b * (M : ℝ) ^ 2) * (1 - concentration (fun _ : Fin M => q)) := by
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hmean : ∀ i, groupMean (fun _ : Fin M => q) i = q i := fun i => by
    simp only [groupMean, realizedMean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hfix : listenerUpdate η (fun _ : Fin M => q) L q = fun _ => q := by
    funext a i
    simp only [listenerUpdate]
    split_ifs <;> ring
  have := drift_law η hb (fun _ : Fin M => q) S L hq
  rw [hfix, sub_self, zero_add] at this
  rw [this]
  simp only [concentration, hmean]

/-- **The relaxation curve** (Eq. B.38): `κ(t) = 1 - (1 - 1/n) e^{-η² t / (b M)}`, with `t`
counted in rounds of `M` interactions. -/
noncomputable def relaxedConcentration (n η b M t : ℝ) : ℝ :=
  1 - (1 - 1 / n) * exp (-(η ^ 2 * t / (b * M)))

/-- **Eq. B.38 starts at balance**: `κ(0) = 1/n`. -/
theorem relaxedConcentration_zero (n η b M : ℝ) : relaxedConcentration n η b M 0 = 1 / n := by
  simp [relaxedConcentration]

/-- **Eq. B.38 solves the identical-agents drift.** Per round of `M` interactions the drift of
`drift_identical` is `η² (1 - κ) / (b M)`, and the curve has exactly this derivative. -/
theorem hasDerivAt_relaxedConcentration (n η b M t : ℝ) :
    HasDerivAt (relaxedConcentration n η b M)
      (η ^ 2 / (b * M) * (1 - relaxedConcentration n η b M t)) t := by
  have hlin : HasDerivAt (fun s : ℝ => -(η ^ 2 * s / (b * M))) (-(η ^ 2 / (b * M))) t := by
    have e : (fun s : ℝ => -(η ^ 2 * s / (b * M))) = fun s => -(η ^ 2 / (b * M)) * s := by
      funext s; ring
    rw [e]
    simpa using (hasDerivAt_id t).const_mul (-(η ^ 2 / (b * M)))
  refine (((hlin.exp).const_mul (1 - 1 / n)).const_sub 1).congr_deriv ?_
  simp only [relaxedConcentration]
  ring

/-- **The time scale of a convention** (Appendix B.9.4). After `b M / η²` rounds the distance
`1 - κ` has shrunk by the factor `e`. -/
theorem relaxedConcentration_timeScale (n : ℝ) {η b M : ℝ} (hη : η ≠ 0) (hb : b ≠ 0)
    (hM : M ≠ 0) :
    1 - relaxedConcentration n η b M (b * M / η ^ 2) = (1 - 1 / n) * exp (-1) := by
  simp only [relaxedConcentration, sub_sub_cancel]
  congr 2
  field_simp

/-- Sanity check for the time scale: `η = 1`, `b = 1`, `M = 10`. -/
theorem relaxedConcentration_timeScale_example :
    1 - relaxedConcentration 2 1 1 10 10 = (1 / 2) * exp (-1) := by
  have := relaxedConcentration_timeScale 2 (η := 1) (b := 1) (M := 10) one_ne_zero one_ne_zero
    (by norm_num)
  norm_num at this ⊢
  exact this

/-! ### Lottery or bias -/

/-- **The sampled channel conserves the group default in expectation** (Appendix B.9.4). Over a
uniform independent speaker and listener and the samples, the group default does not move. With
`η = 1` and `b = 1` this is one step of the voter model, whose group default is a martingale. -/
theorem sampled_groupMean_conserved (η : ℝ) {b : ℕ} (hb : 0 < b) (hM : 0 < M)
    (x : Fin M → Fin n → ℝ) (hx : ∀ a, ∑ i, x a i = 1) (i : Fin n) :
    pairAverage (fun S L => ∑ z : Fin b → Fin n,
      sampleWeight (x S) z * groupMean (listenerUpdate η x L (sampledMessage z)) i) =
      groupMean x i := by
  have h : ∀ S L, ∑ z : Fin b → Fin n,
      sampleWeight (x S) z * groupMean (listenerUpdate η x L (sampledMessage z)) i =
      groupMean (listenerUpdate η x L (x S)) i := fun S L => by
    have e : ∀ z : Fin b → Fin n, sampleWeight (x S) z *
        groupMean (listenerUpdate η x L (sampledMessage z)) i =
        groupMean x i * sampleWeight (x S) z +
          η / M * (sampleWeight (x S) z * sampledMessage z i) -
          (η / M * x L i) * sampleWeight (x S) z := fun z => by
      rw [groupMean_listenerUpdate]; ring
    rw [sum_congr rfl fun z _ => e z, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      ← mul_sum, sum_sampleWeight (hx S), sampled_mean (hx S) hb, groupMean_listenerUpdate]
    ring
  simp only [h]
  exact soft_groupMean_conserved η x i hM

/-- **The selection parameter** `Γ_h = b M h / η` (Eq. B.39). It compares a persistent bias
`h` to the sampling noise. -/
noncomputable def selectionParameter (b M η h : ℝ) : ℝ := b * M * h / η

/-- **The critical group size** `M_c = η / (b |h|)` (Eq. B.39). -/
noncomputable def criticalSize (b η h : ℝ) : ℝ := η / (b * |h|)

/-- **The diffusion approximation of the win probability** of the favored name (Eq. B.39),
`1 / (1 + e^{-Γ_h})`. We record it as a definition; the approximation itself is out of
scope. -/
noncomputable def favoredWinApprox (Γ : ℝ) : ℝ := 1 / (1 + exp (-Γ))

/-- **Lottery below `M_c`, bias above it** (Eq. B.39): `|Γ_h| < 1` exactly when `M < M_c`, for a
nonzero bias and positive `η` and `b`. -/
theorem abs_selectionParameter_lt_one_iff {b M η h : ℝ} (hb : 0 < b) (hM : 0 ≤ M) (hη : 0 < η)
    (hh : h ≠ 0) : |selectionParameter b M η h| < 1 ↔ M < criticalSize b η h := by
  have hbh : 0 < b * |h| := mul_pos hb (abs_pos.2 hh)
  rw [selectionParameter, criticalSize, abs_div, abs_mul, abs_mul, abs_of_pos hb, abs_of_nonneg hM,
    abs_of_pos hη, div_lt_one hη, lt_div_iff₀ hbh]
  constructor <;> intro h <;> linarith

/-- Sanity check for Eq. B.39: with `b = 1`, `η = 1` and `h = 1/10`, the critical size is `10`
and a group of `5` is in the lottery regime. -/
theorem selection_example :
    criticalSize 1 1 (1 / 10) = 10 ∧ |selectionParameter 1 5 1 (1 / 10)| < 1 := by
  refine ⟨by norm_num [criticalSize], ?_⟩
  rw [abs_selectionParameter_lt_one_iff (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num [criticalSize]

/-- With no bias the approximation gives a fair lottery. -/
theorem favoredWinApprox_zero : favoredWinApprox 0 = 1 / 2 := by
  norm_num [favoredWinApprox]

/-- The approximate win probability lies strictly between `0` and `1`. -/
theorem favoredWinApprox_mem_Ioo (Γ : ℝ) : favoredWinApprox Γ ∈ Set.Ioo (0 : ℝ) 1 := by
  have h := exp_pos (-Γ)
  refine ⟨by unfold favoredWinApprox; positivity, ?_⟩
  rw [favoredWinApprox, div_lt_one (by linarith)]
  linarith

/-! ### Pure copying and the tilt -/

/-- **Pure copying makes the listener one-hot** (Appendix B.9.4). With `η = 1` and one sample,
the listener adopts the sampled name. -/
theorem pureCopy_oneHot (x : Fin M → Fin n → ℝ) (L : Fin M) (z : Fin 1 → Fin n) :
    listenerUpdate 1 x L (sampledMessage z) L = Pi.single (z 0) 1 := by
  funext i
  simp only [listenerUpdate, ↓reduceIte, sub_self, zero_mul, zero_add, one_mul, sampledMessage,
    Fin.sum_univ_one, Nat.cast_one, div_one, Pi.single_apply, eq_comm]

/-- **A log-odds tilt** `h` of a state `p`: `pᵢ e^{hᵢ} / ∑ⱼ pⱼ e^{hⱼ}`. A persistent bias acts
on the speaker's sampling this way. -/
noncomputable def tiltVec (p h : Fin n → ℝ) (i : Fin n) : ℝ :=
  p i * exp (h i) / ∑ j, p j * exp (h j)

/-- **The tilt stops acting on a one-hot state** (Appendix B.9.4). Tilting a point mass by any
log-odds leaves it unchanged. -/
theorem tiltVec_single (k : Fin n) (h : Fin n → ℝ) :
    tiltVec (Pi.single k 1) h = Pi.single k 1 := by
  funext i
  have hsum : ∑ j, (Pi.single k (1 : ℝ) : Fin n → ℝ) j * exp (h j) = exp (h k) := by
    simp [Pi.single_apply]
  rw [tiltVec, hsum]
  by_cases hik : i = k
  · subst hik; simp [(exp_pos (h i)).ne']
  · simp [hik]

/-- Sanity check: the tilt does act on a state that is not one-hot. Tilting `(1/2, 1/2)` by
`(log 3, 0)` gives `(3/4, 1/4)`. -/
theorem tiltVec_example : tiltVec ![1 / 2, 1 / 2] ![Real.log 3, 0] 0 = 3 / 4 := by
  simp [tiltVec, Fin.sum_univ_two, exp_log (by norm_num : (0 : ℝ) < 3)]
  norm_num

end LeanInterp.Homogenization
