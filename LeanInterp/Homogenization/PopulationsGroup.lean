import LeanInterp.Homogenization.Examples

/-!
# A population of agents and orchestrated workers (Rios-Sialer, Appendices B.9.3 and B.9.6)

Appendix B.9.3 lets `M` copies of one model interact. Agent `a` reads its own prefix, so it
answers with its own response distribution `P a` and carries its own default behavior. The
**group default** is the average of these defaults (Eq. B.34). The spread of all responses
around the group default splits into the randomness of single agents (**within**) and the
disagreement between their defaults (**between**) (Eq. B.35). Before any agent has spoken all
prefixes agree, so the between term is zero.

Appendix B.9.6 reads three metrics of orchestrated multi-agent systems in these terms. Each
worker returns one score per round. The realized mean `z̄` and the realized variance `V` of the
scores (Eq. B.40) define conformity, polarization and inertia (Table B.8). When the workers
respond independently, `E[V] = (1 - 1/M) Within + Between` (Eq. B.41). Polarization is a fall
of the binary entropy of `z̄`. An exponential relaxation `1 - c e^{-λt}` with `c ≠ 0` and
`λ > 0` shows inertia.

## Main declarations

* `groupDefault`, `totalSpread`, `withinSpread`, `betweenSpread`: Eqs. B.34 and B.35.
* `totalSpread_eq`: `Total = Within + Between` (Eq. B.35).
* `groupDefault_const`, `betweenSpread_const`: round zero.
* `sum_prod_mul_prod`: an expectation of a product under independent coordinates factorizes.
* `rescaleScore`, `realizedMean`, `realizedVariance`: Eq. B.40.
* `expected_realizedVariance`: Eq. B.41.
* `Conformity`, `Polarization`, `Inertia`: Table B.8.
* `polarization_iff_binEntropy_lt`, `inertia_of_exponential`.
-/

namespace LeanInterp.Homogenization

open Finset Real

variable {Y : Type*} [Fintype Y] {n M : ℕ}

/-! ### Eqs. B.34 and B.35: within and between -/

/-- The squared dimension-normalized norm is the mean square of the entries. With no axes both
sides are `0`. -/
theorem rms_sq_eq (v : Fin n → ℝ) : rms v ^ 2 = (∑ i, v i ^ 2) / n := by
  rw [rms_eq, sq_sqrt (by positivity)]

/-- **The group default** (Eq. B.34), `(1/M) ∑ₐ ⟨B⟩(x_{a,t})`: the average of the agents'
default behaviors. Agent `a` answers with the distribution `P a`. -/
noncomputable def groupDefault (P : Fin M → PMF Y) (B : BehaviorCharacterization Y n) :
    Fin n → ℝ :=
  fun i => (∑ a, defaultBehavior (P a) B i) / M

/-- **Total spread** (Eq. B.35): the mean over agents of the expected squared normalized
distance of a response from the group default. -/
noncomputable def totalSpread (P : Fin M → PMF Y) (B : BehaviorCharacterization Y n) : ℝ :=
  (∑ a, expectation (P a) fun y => rms (fun i => B.score y i - groupDefault P B i) ^ 2) / M

/-- **Within spread** (Eq. B.35): the mean over agents of each agent's expected squared
deviance from its own default. It measures the randomness of single agents. -/
noncomputable def withinSpread (P : Fin M → PMF Y) (B : BehaviorCharacterization Y n) : ℝ :=
  (∑ a, expectation (P a) fun y => localDeviance (P a) B y ^ 2) / M

/-- **Between spread** (Eq. B.35): the mean squared normalized distance of the agents' defaults
from the group default. It measures disagreement between agents. -/
noncomputable def betweenSpread (P : Fin M → PMF Y) (B : BehaviorCharacterization Y n) : ℝ :=
  (∑ a, rms (fun i => defaultBehavior (P a) B i - groupDefault P B i) ^ 2) / M

/-- The weighted squared distance to any point `c` is the squared distance to the weighted mean
plus the squared distance from the mean to `c`. -/
theorem sum_mul_sq_sub_eq {ι : Type*} [Fintype ι] (p b : ι → ℝ) (hp : ∑ y, p y = 1) (c : ℝ) :
    ∑ y, p y * (b y - c) ^ 2 =
      ∑ y, p y * (b y - ∑ z, p z * b z) ^ 2 + ((∑ z, p z * b z) - c) ^ 2 := by
  set d := ∑ z, p z * b z with hd
  have h : ∀ y, p y * (b y - c) ^ 2 =
      p y * (b y - d) ^ 2 + (2 * (d - c)) * (p y * b y) + (c ^ 2 - d ^ 2) * p y := by
    intro y; ring
  rw [sum_congr rfl fun y _ => h y, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hp,
    ← hd]
  ring

omit [Fintype Y] in
/-- **One agent's split.** The expected squared distance of its responses from a point `c` is
its expected squared deviance plus the squared distance from its default to `c`. -/
theorem expectation_sqDist [Finite Y] (P : PMF Y) (B : BehaviorCharacterization Y n)
    (c : Fin n → ℝ) :
    expectation P (fun y => rms (fun i => B.score y i - c i) ^ 2) =
      expectation P (fun y => localDeviance P B y ^ 2) +
        rms (fun i => defaultBehavior P B i - c i) ^ 2 := by
  have := Fintype.ofFinite Y
  have hp := (isProbabilityVector_pmf P).2
  have swap : ∀ f : Y → Fin n → ℝ, ∑ y, (P y).toReal * ((∑ i, f y i ^ 2) / n) =
      (∑ i, ∑ y, (P y).toReal * f y i ^ 2) / n := by
    intro f
    simp only [mul_div_assoc', mul_sum, ← sum_div]
    rw [sum_comm]
  simp only [localDeviance, deviance, orientation, rms_sq_eq, expectation_eq_sum, swap]
  simp only [defaultBehavior, expectation_eq_sum]
  rw [← add_div, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => sum_mul_sq_sub_eq _ (fun y => B.score y i) hp (c i)

omit [Fintype Y] in
/-- **Within and between** (Eq. B.35): `Total = Within + Between`. Add and subtract each agent's
own default behavior; the cross term vanishes because each response averages to its agent's
default. -/
theorem totalSpread_eq [Finite Y] (P : Fin M → PMF Y) (B : BehaviorCharacterization Y n) :
    totalSpread P B = withinSpread P B + betweenSpread P B := by
  unfold totalSpread withinSpread betweenSpread
  rw [← add_div, ← sum_add_distrib]
  simp only [expectation_sqDist]

omit [Fintype Y] in
/-- **Round zero, group default.** When every agent answers with the same distribution `P₀`
(every memory is empty), the group default is the default behavior of `P₀`. -/
theorem groupDefault_const (P₀ : PMF Y) (B : BehaviorCharacterization Y n) (hM : 0 < M) :
    groupDefault (fun _ : Fin M => P₀) B = defaultBehavior P₀ B := by
  funext i
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  simp [groupDefault, hMR]

omit [Fintype Y] in
/-- **Round zero, between term** (Appendix B.9.3): `Between₀ = 0`. The single-model
measurements of the paper are round zero of the population process. -/
theorem betweenSpread_const (P₀ : PMF Y) (B : BehaviorCharacterization Y n) (hM : 0 < M) :
    betweenSpread (fun _ : Fin M => P₀) B = 0 := by
  simp [betweenSpread, groupDefault_const P₀ B hM, rms_sq_eq]

/-- Sanity check for the round-zero hypotheses: with two agents on the even split, the group
default is `1/2` and the between term is `0`. -/
theorem roundZero_example :
    groupDefault (fun _ : Fin 2 => uniformResponses Bool) evenSplit 0 = 1 / 2 ∧
      betweenSpread (fun _ : Fin 2 => uniformResponses Bool) evenSplit = 0 :=
  ⟨by rw [groupDefault_const _ _ (by norm_num), evenSplit_default],
    betweenSpread_const _ _ (by norm_num)⟩

/-- Two agents for a sanity check: one answers uniformly on the even split, one always answers
`true`. -/
noncomputable def mixedPair : Fin 2 → PMF Bool := ![uniformResponses Bool, PMF.pure true]

/-- The defaults of the two agents are `1/2` and `1`. -/
theorem mixedPair_default (a : Fin 2) :
    defaultBehavior (mixedPair a) evenSplit 0 = ![1 / 2, 1] a := by
  fin_cases a
  · simpa [mixedPair] using evenSplit_default
  · simp [mixedPair, defaultBehavior, expectation_eq_sum, PMF.pure_apply, evenSplit]

/-- Sanity check for Eq. B.35: both terms are positive. `Within = 1/8` and `Between = 1/16`. -/
theorem mixedPair_within_between :
    withinSpread mixedPair evenSplit = 1 / 8 ∧ betweenSpread mixedPair evenSplit = 1 / 16 := by
  constructor
  · simp only [withinSpread, Fin.sum_univ_two, localDeviance_binary _ _ evenSplit_binary,
      mixedPair_default]
    simp [mixedPair, expectation_eq_sum, PMF.pure_apply, evenSplit, uniformResponses,
      IsProbabilityVector.toPMF_toReal, uniformVector]
    norm_num
  · simp only [betweenSpread, groupDefault, rms_sq_eq, Fin.sum_univ_two, Fin.sum_univ_one,
      mixedPair_default]
    norm_num

/-! ### Independent coordinates -/

/-- **Independence factorizes.** Under product weights `∏ₐ w_a(y_a)`, the expectation of a
product `∏ₐ h_a(y_a)` is the product of the coordinate expectations. -/
theorem sum_prod_mul_prod {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (w h : ι → κ → ℝ) :
    ∑ y : ι → κ, (∏ a, w a (y a)) * ∏ a, h a (y a) = ∏ a, ∑ z, w a z * h a z := by
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun y _ => (prod_mul_distrib).symm

section Independent

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (w : ι → κ → ℝ)

/-- **One coordinate.** If each coordinate's weights add up to `1`, the product expectation of a
function of coordinate `a` is its expectation under `w a`. -/
theorem sum_prod_eval (hw : ∀ c, ∑ z, w c z = 1) (a : ι) (f : κ → ℝ) :
    ∑ y : ι → κ, (∏ c, w c (y c)) * f (y a) = ∑ z, w a z * f z := by
  have h := sum_prod_mul_prod w fun c z => if c = a then f z else 1
  have hl : ∀ y : ι → κ, ∏ c, (if c = a then f (y c) else 1) = f (y a) := fun y => by
    rw [prod_ite_eq' univ a]; simp
  have hr : ∀ c, ∑ z, w c z * (if c = a then f z else 1) =
      if c = a then ∑ z, w a z * f z else 1 := fun c => by
    by_cases hc : c = a
    · subst hc; simp
    · simp [hc, hw c]
  simp only [hl, hr, prod_ite_eq' univ a, mem_univ, ↓reduceIte] at h
  exact h

/-- **Two distinct coordinates are independent.** The product expectation of `f(y_a) g(y_b)`
with `a ≠ b` is the product of the two coordinate expectations. -/
theorem sum_prod_eval_two (hw : ∀ c, ∑ z, w c z = 1) {a b : ι} (hab : a ≠ b)
    (f g : κ → ℝ) :
    ∑ y : ι → κ, (∏ c, w c (y c)) * (f (y a) * g (y b)) =
      (∑ z, w a z * f z) * ∑ z, w b z * g z := by
  have h := sum_prod_mul_prod w fun c z =>
    (if c = a then f z else 1) * (if c = b then g z else 1)
  have hl : ∀ y : ι → κ, ∏ c, (if c = a then f (y c) else 1) * (if c = b then g (y c) else 1)
      = f (y a) * g (y b) := fun y => by
    rw [prod_mul_distrib, prod_ite_eq' univ a, prod_ite_eq' univ b]; simp
  have hr : ∀ c, ∑ z, w c z * ((if c = a then f z else 1) * (if c = b then g z else 1)) =
      (if c = a then ∑ z, w a z * f z else 1) * (if c = b then ∑ z, w b z * g z else 1) :=
    fun c => by
      by_cases ha : c = a
      · subst ha; simp [hab]
      · by_cases hb : c = b
        · subst hb; simp [ha]
        · simp [ha, hb, hw c]
  simp only [hl, hr, prod_mul_distrib, prod_ite_eq' univ a, prod_ite_eq' univ b, mem_univ,
    ↓reduceIte] at h
  exact h

end Independent

/-! ### Eq. B.40: orchestrated workers -/

/-- **Rescaled score** (Eq. B.40): a raw score on the scale `[r_min, r_max]` mapped to `[0, 1]`.
It is one behavior axis. -/
noncomputable def rescaleScore (rmin rmax r : ℝ) : ℝ := (r - rmin) / (rmax - rmin)

/-- The rescaled score lies in `[0, 1]` for a raw score on a nondegenerate scale. -/
theorem rescaleScore_mem {rmin rmax r : ℝ} (hlt : rmin < rmax) (h1 : rmin ≤ r)
    (h2 : r ≤ rmax) : rescaleScore rmin rmax r ∈ Set.Icc (0 : ℝ) 1 := by
  have hd : 0 < rmax - rmin := by linarith
  exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩

/-- Sanity check: on the scale `[1, 5]` the raw score `3` rescales to `1/2`. -/
theorem rescaleScore_example : rescaleScore 1 5 3 = 1 / 2 := by
  norm_num [rescaleScore]

/-- **Realized mean** `z̄ = (1/M) ∑ₐ zₐ` of the workers' scores in one round (Eq. B.40). -/
noncomputable def realizedMean (z : Fin M → ℝ) : ℝ := (∑ a, z a) / M

/-- **Realized variance** `V = (1/M) ∑ₐ (zₐ - z̄)²` of the workers' scores (Eq. B.40). -/
noncomputable def realizedVariance (z : Fin M → ℝ) : ℝ :=
  (∑ a, (z a - realizedMean z) ^ 2) / M

/-- The realized variance is the mean square minus the squared mean, for at least one worker. -/
theorem realizedVariance_eq (z : Fin M → ℝ) (hM : 0 < M) :
    realizedVariance z = (∑ a, z a ^ 2) / M - realizedMean z ^ 2 := by
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have h := sum_mul_sq_sub_eq (fun _ : Fin M => (1 : ℝ) / M) z (by simp [hMR]) 0
  simp only [sub_zero, ← mul_sum, one_div] at h
  unfold realizedVariance realizedMean
  rw [inv_mul_eq_div, inv_mul_eq_div] at h
  have h' : (∑ a, (z a - (∑ b, z b) / M) ^ 2) / M =
      (∑ a, z a ^ 2) / M - ((∑ b, z b) / M) ^ 2 := by
    simp only [div_eq_inv_mul, mul_sum] at h ⊢
    linarith
  exact h'

/-! ### Eq. B.41: conformity mixes the within and between terms -/

section Conformity

variable (P : Fin M → PMF Y) (B : BehaviorCharacterization Y 1)

/-- **The expected realized variance** of one round. Each worker `a` answers independently with
`P a`, so a round has product weights `∏ₐ P a (y_a)`, and worker `a` scores `B(y_a)`. -/
noncomputable def expectedRealizedVariance : ℝ :=
  ∑ y : Fin M → Y, (∏ a, (P a (y a)).toReal) * realizedVariance fun a => B.score (y a) 0

/-- **Eq. B.41**: `E[V] = (1 - 1/M) Within + Between` for independent workers and one axis. The
factor on the within term is the sampling error of the realized mean. A fall of the score
variance can come from less randomness or from less disagreement. -/
theorem expected_realizedVariance (hM : 0 < M) :
    expectedRealizedVariance P B =
      (1 - 1 / M) * withinSpread P B + betweenSpread P B := by
  classical
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  let w : Fin M → Y → ℝ := fun a z => (P a z).toReal
  have hw : ∀ c, ∑ z, w c z = 1 := fun c => (isProbabilityVector_pmf (P c)).2
  let s : Y → ℝ := fun z => B.score z 0
  let μ : Fin M → ℝ := fun a => defaultBehavior (P a) B 0
  let m2 : Fin M → ℝ := fun a => expectation (P a) fun z => s z ^ 2
  have hμ : ∀ a, ∑ z, w a z * s z = μ a := fun a => (expectation_eq_sum _ _).symm
  have hm2 : ∀ a, ∑ z, w a z * s z ^ 2 = m2 a := fun a => (expectation_eq_sum _ _).symm
  -- Pairwise second moments under the product weights.
  have hpair : ∀ a b, ∑ y : Fin M → Y, (∏ c, w c (y c)) * (s (y a) * s (y b)) =
      μ a * μ b + if a = b then m2 a - μ a ^ 2 else 0 := fun a b => by
    by_cases hab : a = b
    · subst hab
      have h := sum_prod_eval w hw a fun z => s z ^ 2
      rw [hm2] at h
      simp only [← sq, h, ↓reduceIte]
      ring
    · rw [sum_prod_eval_two w hw hab, hμ, hμ]
      simp [hab]
  -- The expected realized variance in moments.
  have hV : expectedRealizedVariance P B =
      (∑ a, m2 a) / M - ((∑ a, μ a) ^ 2 + ∑ a, (m2 a - μ a ^ 2)) / (M : ℝ) ^ 2 := by
    have e : ∀ y : Fin M → Y, (∏ a, w a (y a)) * realizedVariance (fun a => s (y a)) =
        (∑ a, (∏ c, w c (y c)) * s (y a) ^ 2) / M -
          (∑ a, ∑ b, (∏ c, w c (y c)) * (s (y a) * s (y b))) / (M : ℝ) ^ 2 := fun y => by
      have hsq : ∑ a, ∑ b, (∏ c, w c (y c)) * (s (y a) * s (y b)) =
          (∏ c, w c (y c)) * (∑ a, s (y a)) ^ 2 := by
        rw [sq, sum_mul_sum, mul_sum]
        simp only [mul_sum]
      rw [realizedVariance_eq _ hM, realizedMean, hsq, ← mul_sum]
      field_simp
    have hX : ∑ y : Fin M → Y, ∑ a, (∏ c, w c (y c)) * s (y a) ^ 2 = ∑ a, m2 a := by
      rw [sum_comm]
      exact sum_congr rfl fun a _ => (sum_prod_eval w hw a fun z => s z ^ 2).trans (hm2 a)
    have hXX : ∑ y : Fin M → Y, ∑ a, ∑ b, (∏ c, w c (y c)) * (s (y a) * s (y b)) =
        (∑ a, μ a) ^ 2 + ∑ a, (m2 a - μ a ^ 2) := by
      rw [sum_comm]
      rw [sum_congr rfl fun a _ => sum_comm]
      simp only [hpair, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]
      rw [sq, sum_mul_sum]
    change ∑ y : Fin M → Y, (∏ a, w a (y a)) * realizedVariance (fun a => s (y a)) = _
    rw [sum_congr rfl fun y _ => e y, sum_sub_distrib, ← sum_div, ← sum_div, hX, hXX]
  -- Within and between in moments.
  have hW : withinSpread P B = (∑ a, (m2 a - μ a ^ 2)) / M := by
    unfold withinSpread
    congr 1
    refine sum_congr rfl fun a _ => ?_
    simp only [localDeviance, deviance_one_axis, sq_abs]
    rw [expectation_sq_sub]
    change m2 a - 2 * μ a * μ a + μ a ^ 2 = _
    ring
  have hB : betweenSpread P B = realizedVariance μ := by
    simp only [betweenSpread, rms_sq_eq, Fin.sum_univ_one, Nat.cast_one, div_one]
    rfl
  rw [hV, hW, hB, realizedVariance_eq μ hM, realizedMean, sum_sub_distrib]
  field_simp
  ring

end Conformity

/-! ### Table B.8: conformity, polarization and inertia -/

/-- **Conformity** between rounds `t` and `t + 1` (Table B.8): the realized variance falls. -/
def Conformity (V : ℕ → ℝ) (t : ℕ) : Prop := V (t + 1) < V t

/-- **Polarization** between rounds `t` and `t + 1` (Table B.8): the realized mean moves closer
to the nearest endpoint of `[0, 1]`. -/
def Polarization (zbar : ℕ → ℝ) (t : ℕ) : Prop :=
  min (zbar (t + 1)) (1 - zbar (t + 1)) < min (zbar t) (1 - zbar t)

/-- **Inertia** at round `t` (Table B.8): the step of the realized mean shrinks. -/
def Inertia (zbar : ℕ → ℝ) (t : ℕ) : Prop :=
  |zbar (t + 2) - zbar (t + 1)| < |zbar (t + 1) - zbar t|

/-- The binary entropy of `p` equals that of the distance from `p` to the nearest endpoint. -/
theorem binEntropy_min (p : ℝ) : binEntropy (min p (1 - p)) = binEntropy p := by
  rcases le_total p (1 - p) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, binEntropy_one_sub]

/-- The distance to the nearest endpoint of a point of `[0, 1]` lies in `[0, 1/2]`. -/
theorem min_one_sub_mem {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    min p (1 - p) ∈ Set.Icc (0 : ℝ) 2⁻¹ := by
  refine ⟨le_min hp.1 (by linarith [hp.2]), ?_⟩
  rcases le_total p (1 - p) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

/-- **Polarization is a fall of binary entropy** (Appendix B.9.6). For realized means in
`[0, 1]`, polarization holds between two rounds exactly when the binary entropy of
`(z̄, 1 - z̄)` falls. Binary entropy grows with the distance to the nearest endpoint. -/
theorem polarization_iff_binEntropy_lt (zbar : ℕ → ℝ) (t : ℕ)
    (h0 : zbar t ∈ Set.Icc (0 : ℝ) 1) (h1 : zbar (t + 1) ∈ Set.Icc (0 : ℝ) 1) :
    Polarization zbar t ↔ binEntropy (zbar (t + 1)) < binEntropy (zbar t) := by
  rw [Polarization, ← binEntropy_min (zbar t), ← binEntropy_min (zbar (t + 1))]
  exact (binEntropy_strictMonoOn.lt_iff_lt (min_one_sub_mem h1) (min_one_sub_mem h0)).symm

/-- Sanity check: a realized mean moving from `2/5` to `1/5` polarizes, so the binary entropy
falls. -/
theorem polarization_example : binEntropy (1 / 5) < binEntropy (2 / 5) := by
  have := (polarization_iff_binEntropy_lt (fun t : ℕ => if t = 0 then (2 : ℝ) / 5 else 1 / 5) 0
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])).1 (by norm_num [Polarization])
  simpa using this

/-- **Exponential relaxation shows inertia** (Appendix B.9.6). A trajectory
`1 - c e^{-λ t}` with `c ≠ 0` and `λ > 0` satisfies the inertia condition at every round. Each
step is the fraction `e^{-λ}` of the last. -/
theorem inertia_of_exponential {c lam : ℝ} (hc : c ≠ 0) (hlam : 0 < lam) (t : ℕ) :
    Inertia (fun s : ℕ => 1 - c * exp (-lam * s)) t := by
  have step : ∀ s : ℕ, (1 - c * exp (-lam * (s + 1 : ℕ))) - (1 - c * exp (-lam * s)) =
      c * exp (-lam * s) * (1 - exp (-lam)) := fun s => by
    have : exp (-lam * (s + 1 : ℕ)) = exp (-lam * s) * exp (-lam) := by
      rw [← exp_add]; push_cast; ring_nf
    rw [this]; ring
  have hq : exp (-lam) < 1 := exp_lt_one_iff.2 (by linarith)
  have hpos : 0 < |c| * (1 - exp (-lam)) := mul_pos (abs_pos.2 hc) (by linarith)
  unfold Inertia
  rw [show t + 2 = (t + 1) + 1 from rfl, step (t + 1), step t, abs_mul, abs_mul, abs_mul,
    abs_mul, abs_of_pos (exp_pos _), abs_of_pos (exp_pos _), abs_of_pos (sub_pos.2 hq)]
  have hlt : exp (-lam * ((t + 1 : ℕ) : ℝ)) < exp (-lam * (t : ℝ)) :=
    exp_lt_exp.2 (by push_cast; nlinarith)
  nlinarith [mul_lt_mul_of_pos_left hlt hpos]

/-- Sanity check for the hypotheses of `inertia_of_exponential`: `c = 1/2` and `λ = 1`. -/
theorem inertia_example : Inertia (fun s : ℕ => 1 - (1 / 2) * exp (-1 * s)) 0 :=
  inertia_of_exponential (by norm_num) (by norm_num) 0

end LeanInterp.Homogenization
