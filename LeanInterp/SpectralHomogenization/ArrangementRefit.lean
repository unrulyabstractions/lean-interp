import LeanInterp.SpectralHomogenization.RefitSpectrum

/-!
# Refitting a law on arrangements: what survives on average, and how sets lump

We read a model as a law on **arrangements**: tuples of components, such as a region, a family
photograph and an archive slot filled in one way. The tuples are enumerated as `Fin n`. A
**readout** `c : Fin n → Fin n'` sends a tuple to something we can see in it, such as the atom in
one slot or the pair of atoms in two slots. The **marginal** of a law `q` under the readout is its
pushforward `c_* q`.

One round of refitting draws `m` tuples from the law and refits to their empirical frequencies
(`retrainStep`). This file proves three exact facts about it.

* **Every linear statistic is kept on average.** `E[E_{p̂} a] = E_p a` for every function `a` of
  the tuple, at every round (`retrainExpect_lawMean`). So every marginal of every order and the
  mass of every set of tuples keep their expected value (`retrainExpect_pushLaw`).
* **A readout lumps exactly.** The marginal chain under a readout is itself a refit chain on the
  readout's values (`retrainExpect_comp_pushLaw`). In particular the mass of any set of tuples
  follows the two-type chain of its own mass (`retrainExpect_setMass_lump`). Two sets with equal
  mass have the same law of mass at every round, whatever their arrangement
  (`retrainExpect_setMass_eq_of_mass_eq`). So the loss of a rare arrangement says nothing about
  arrangement: a single rare tuple is lost in the same way.
* **Joint structure of order two and three decays at the exact refit rate, on average.** The
  covariance of two readouts is multiplied by `λ_2 = 1 - 1/m` per round
  (`retrain_centralCov`), and the joint third central moment of three readouts by
  `λ_3 = (1 - 1/m)(1 - 2/m)` (`retrain_centralMoment3`). With slot indicators these are the
  pairwise and the three-way joint cumulants. These statements are about the mean over runs. They
  are the classical bias of the sample covariance and of the sample third central moment.

The decay of the mean is partly a cancellation between runs that fix on opposite signs. The size
of the arrangement in one run is a second moment, which this file does not treat.

## Main declarations

* `lawMean`, `pushLaw`, `setMass`, `centralCov`, `centralMoment3`.
* `retrainExpect_lawMean`, `retrainExpect_pushLaw`: linear statistics are kept on average.
* `retrainExpect_comp_pushLaw`, `retrainExpect_setMass_lump`,
  `retrainExpect_setMass_eq_of_mass_eq`: lumping.
* `retrain_centralCov`, `retrain_centralMoment3` and their iterates `retrainExpect_centralCov`,
  `retrainExpect_centralMoment3`.
-/

namespace LeanInterp.SpectralHomogenization

open Finset LeanInterp.Homogenization LeanInterp.BehaviorDynamics

variable {n m : ℕ}

/-! ### Linear statistics -/

/-- **The mean of a statistic** `a` under a law `q` on tuples: `E_q a = ∑ᵢ q(i) a(i)`. Every
marginal probability and every set mass is such a mean. -/
def lawMean (q a : Fin n → ℝ) : ℝ := ∑ i, q i * a i

/-- The mean under an empirical law is the average over the draws. -/
theorem lawMean_sampledMessage (z : Fin m → Fin n) (a : Fin n → ℝ) :
    lawMean (sampledMessage z) a = (∑ j, a (z j)) / m := by
  simp only [lawMean, sampledMessage, div_mul_eq_mul_div, ← sum_div, sum_mul, ite_mul, one_mul,
    zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]

/-- Shifting a statistic by a constant shifts its mean by the same constant, under a law of
total mass `1`. -/
theorem lawMean_sub_const {q : Fin n → ℝ} (hq : ∑ i, q i = 1) (a : Fin n → ℝ) (c : ℝ) :
    lawMean q (fun i => a i - c) = lawMean q a - c := by
  simp only [lawMean, mul_sub, sum_sub_distrib, ← sum_mul, hq, one_mul]

/-- **Draws at distinct positions are independent**, for any functions. If the positions `j` are
distinct, the mean of `∏ₖ φₖ(z(jₖ))` over the samples is `∏ₖ E_p φₖ`. This extends
`sum_sampleWeight_prod_indicator` from indicators to all functions. -/
theorem sum_sampleWeight_prod_apply {p : Fin n → ℝ} (hp : ∑ i, p i = 1) {d : ℕ}
    {j : Fin d → Fin m} (hj : Function.Injective j) (φ : Fin d → Fin n → ℝ) :
    ∑ z : Fin m → Fin n, sampleWeight p z * ∏ k, φ k (z (j k)) = ∏ k, lawMean p (φ k) := by
  have hpick : ∀ z : Fin m → Fin n, ∏ k, φ k (z (j k)) =
      ∑ s : Fin d → Fin n, (∏ k, φ k (s k)) * ∏ k, (if z (j k) = s k then (1 : ℝ) else 0) :=
    fun z => by
      have hk : ∀ k, φ k (z (j k)) = ∑ a, φ k a * (if z (j k) = a then (1 : ℝ) else 0) :=
        fun k => by simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
      simp only [hk, Fintype.prod_sum, prod_mul_distrib]
  have hs : ∀ s : Fin d → Fin n, ∑ z : Fin m → Fin n, sampleWeight p z *
      ((∏ k, φ k (s k)) * ∏ k, (if z (j k) = s k then (1 : ℝ) else 0)) =
        ∏ k, (φ k (s k) * p (s k)) := fun s => by
    simp only [mul_left_comm (sampleWeight p _), ← mul_sum,
      sum_sampleWeight_prod_indicator hp hj, prod_mul_distrib]
  simp only [hpick, mul_sum]
  rw [sum_comm]
  simp only [hs, lawMean]
  rw [Fintype.prod_sum]
  simp only [mul_comm (p _)]

/-- Two draws at distinct positions are independent. -/
theorem sum_sampleWeight_apply_two {p : Fin n → ℝ} (hp : ∑ i, p i = 1) {a b : Fin m}
    (hab : a ≠ b) (f g : Fin n → ℝ) :
    ∑ z : Fin m → Fin n, sampleWeight p z * (f (z a) * g (z b)) = lawMean p f * lawMean p g := by
  have hj : Function.Injective ![a, b] := (injective_finTwo_iff _).2 (by simpa using hab)
  have h := sum_sampleWeight_prod_apply hp hj ![f, g]
  simpa [Fin.prod_univ_two] using h

/-- Three draws at distinct positions are independent. -/
theorem sum_sampleWeight_apply_three {p : Fin n → ℝ} (hp : ∑ i, p i = 1) {a b c : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f g h : Fin n → ℝ) :
    ∑ z : Fin m → Fin n, sampleWeight p z * (f (z a) * g (z b) * h (z c)) =
      lawMean p f * lawMean p g * lawMean p h := by
  have hj : Function.Injective ![a, b, c] := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  have hprod := sum_sampleWeight_prod_apply hp hj ![f, g, h]
  simpa [Fin.prod_univ_three, mul_assoc] using hprod

/-- One draw has the law `p`. -/
theorem sum_sampleWeight_apply_one {p : Fin n → ℝ} (hp : ∑ i, p i = 1) (a : Fin m)
    (f : Fin n → ℝ) : ∑ z : Fin m → Fin n, sampleWeight p z * f (z a) = lawMean p f :=
  sampleWeight_eval hp a f

/-- **One round keeps every linear statistic on average**: `E[E_{p̂} a] = E_p a`. -/
theorem retrain_lawMean (hm : 0 < m) {p : Fin n → ℝ} (hp : ∑ i, p i = 1) (a : Fin n → ℝ) :
    retrainStep m (fun q => lawMean q a) p = lawMean p a := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [retrainStep, lawMean_sampledMessage, mul_div_assoc', ← sum_div, mul_sum]
  rw [sum_comm]
  simp only [sum_sampleWeight_apply_one hp, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

/-- **An eigenfunction on the simplex iterates.** If one round multiplies `F` by `λ` at every law
of total mass `1`, then `t` rounds multiply it by `λ^t`. -/
theorem retrainExpect_of_eigen (hm : 0 < m) {F : (Fin n → ℝ) → ℝ} {lam : ℝ}
    (hF : ∀ q : Fin n → ℝ, ∑ i, q i = 1 → retrainStep m F q = lam * F q) (t : ℕ)
    {p : Fin n → ℝ} (hp : ∑ i, p i = 1) : retrainExpect m t F p = lam ^ t * F p := by
  induction t generalizing p with
  | zero => simp
  | succ t ih =>
    rw [retrainExpect_succ]
    simp only [fun z => ih (sum_sampledMessage hm z)]
    simp only [mul_left_comm (sampleWeight p _), ← mul_sum]
    change lam ^ t * retrainStep m F p = _
    rw [hF p hp]
    ring

/-- **Every linear statistic keeps its mean for ever** (eigenvalue `1`, the default). -/
theorem retrainExpect_lawMean (hm : 0 < m) (t : ℕ) {p : Fin n → ℝ} (hp : ∑ i, p i = 1)
    (a : Fin n → ℝ) : retrainExpect m t (fun q => lawMean q a) p = lawMean p a := by
  rw [retrainExpect_of_eigen hm (lam := 1) (fun q hq => by rw [retrain_lawMean hm hq, one_mul])
    t hp, one_pow, one_mul]

/-! ### Readouts and lumping -/

/-- **The marginal under a readout** `c`: the pushforward `(c_* q)(j) = ∑_{c(i) = j} q(i)`. With
`c` the atom in one slot it is a one-slot marginal; with `c` the pair of atoms in two slots it
is a two-slot marginal. -/
def pushLaw {n' : ℕ} (c : Fin n → Fin n') (q : Fin n → ℝ) (j : Fin n') : ℝ :=
  ∑ i, if c i = j then q i else 0

/-- A marginal probability is the mean of an indicator. -/
theorem pushLaw_eq_lawMean {n' : ℕ} (c : Fin n → Fin n') (q : Fin n → ℝ) (j : Fin n') :
    pushLaw c q j = lawMean q (fun i => if c i = j then 1 else 0) := by
  simp only [pushLaw, lawMean, mul_ite, mul_one, mul_zero]

/-- **Every marginal keeps its mean for ever**, under every readout. -/
theorem retrainExpect_pushLaw (hm : 0 < m) (t : ℕ) {p : Fin n → ℝ} (hp : ∑ i, p i = 1)
    {n' : ℕ} (c : Fin n → Fin n') (j : Fin n') :
    retrainExpect m t (fun q => pushLaw c q j) p = pushLaw c p j := by
  simp only [pushLaw_eq_lawMean]
  exact retrainExpect_lawMean hm t hp _

/-- The marginal of an empirical law is the empirical law of the read-out draws. -/
theorem pushLaw_sampledMessage {n' : ℕ} (c : Fin n → Fin n') (z : Fin m → Fin n) :
    pushLaw c (sampledMessage z) = sampledMessage (c ∘ z) := by
  funext j
  have hcount : ∀ i, (if c i = j then (∑ l, if z l = i then (1 : ℝ) else 0) / m else 0) =
      (∑ l, (if z l = i then (1 : ℝ) else 0) * (if c i = j then 1 else 0)) / m := fun i => by
    split_ifs <;> simp
  simp only [pushLaw, sampledMessage, Function.comp_apply, hcount, ← sum_div]
  rw [sum_comm]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]

/-- **Sample weights push forward.** Averaging a function of the read-out draws over samples
from `p` is averaging it over samples from the marginal `c_* p`. -/
theorem sum_sampleWeight_comp {n' : ℕ} (c : Fin n → Fin n') (p : Fin n → ℝ)
    (G : (Fin m → Fin n') → ℝ) :
    ∑ z : Fin m → Fin n, sampleWeight p z * G (c ∘ z) =
      ∑ z' : Fin m → Fin n', sampleWeight (pushLaw c p) z' * G z' := by
  have hfiber : ∀ z : Fin m → Fin n, G (c ∘ z) =
      ∑ z' : Fin m → Fin n', (∏ l, if c (z l) = z' l then (1 : ℝ) else 0) * G z' := fun z => by
    rw [sum_eq_single (c ∘ z)]
    · simp
    · intro z' _ hz'
      obtain ⟨l, hl⟩ : ∃ l, c (z l) ≠ z' l := by
        by_contra h
        push Not at h
        exact hz' (funext fun l => (h l).symm)
      rw [prod_eq_zero (mem_univ l) (ite_eq_right hl), zero_mul]
    · simp
  simp only [hfiber, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z' _ => ?_
  simp only [← mul_assoc, ← sum_mul, sampleWeight, ← prod_mul_distrib]
  congr 1
  rw [← Fintype.prod_sum fun l i => p i * if c i = z' l then (1 : ℝ) else 0]
  refine prod_congr rfl fun l _ => ?_
  simp only [pushLaw, mul_ite, mul_one, mul_zero]

/-- **One round commutes with a readout**: refitting, then reading out, is reading out, then
refitting the marginal. -/
theorem retrainStep_comp_pushLaw {n' : ℕ} (c : Fin n → Fin n') (F : (Fin n' → ℝ) → ℝ)
    (p : Fin n → ℝ) :
    retrainStep m (fun q => F (pushLaw c q)) p = retrainStep m F (pushLaw c p) := by
  simp only [retrainStep, pushLaw_sampledMessage]
  exact sum_sampleWeight_comp c p fun z' => F (sampledMessage z')

/-- **A readout lumps the chain exactly**: for every observable `F` of the marginal and every
number of rounds, `E[F(c_* p_t) | p₀ = p] = E[F(r_t) | r₀ = c_* p]`, where `r` is the refit chain
on the readout's values. So the marginal chain of a slot is a refit chain on the slot's atoms. -/
theorem retrainExpect_comp_pushLaw {n' : ℕ} (c : Fin n → Fin n') (t : ℕ)
    (F : (Fin n' → ℝ) → ℝ) (p : Fin n → ℝ) :
    retrainExpect m t (fun q => F (pushLaw c q)) p = retrainExpect m t F (pushLaw c p) := by
  induction t generalizing F with
  | zero => rfl
  | succ t ih =>
    rw [retrainExpect_succ', retrainExpect_succ']
    have hstep : retrainStep m (fun q => F (pushLaw c q)) =
        fun q => retrainStep m F (pushLaw c q) := funext (retrainStep_comp_pushLaw c F)
    rw [hstep]
    exact ih (retrainStep m F)

/-- **The mass of a set of tuples** `S`: `q(S) = ∑_{i ∈ S} q(i)`. -/
def setMass (S : Finset (Fin n)) (q : Fin n → ℝ) : ℝ := ∑ i ∈ S, q i

/-- The readout that asks whether a tuple lies in `S`: `0` inside, `1` outside. -/
def setReadout (S : Finset (Fin n)) (i : Fin n) : Fin 2 := if i ∈ S then 0 else 1

/-- **The two-type law of a mass** `x`: `x` on type `0`, `1 - x` on type `1`. -/
def twoTypeLaw (x : ℝ) : Fin 2 → ℝ := ![x, 1 - x]

/-- The marginal under the set readout is the two-type law of the set's mass. -/
theorem pushLaw_setReadout (S : Finset (Fin n)) {q : Fin n → ℝ} (hq : ∑ i, q i = 1) :
    pushLaw (setReadout S) q = twoTypeLaw (setMass S q) := by
  have hzero : pushLaw (setReadout S) q 0 = setMass S q := by
    simp only [pushLaw, setReadout, setMass, ite_eq_left_iff, one_ne_zero, imp_false,
      not_not]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  have hone : pushLaw (setReadout S) q 1 = 1 - setMass S q := by
    have hsplit : ∀ i, (if setReadout S i = 0 then q i else 0) +
        (if setReadout S i = 1 then q i else 0) = q i := fun i => by
      unfold setReadout
      split_ifs <;> simp_all
    have hsum := congrArg (fun f => ∑ i, f i) (funext hsplit)
    simp only [sum_add_distrib, hq] at hsum
    rw [← hzero, pushLaw, pushLaw]
    linarith
  funext j
  fin_cases j
  · simpa [twoTypeLaw] using hzero
  · simpa [twoTypeLaw] using hone

/-- **The mass of a set lumps to the two-type chain** (Wright-Fisher on two types). For every
observable `g` of the mass and every number of rounds, the expected value from `p` equals the
expected value of the two-type chain started at mass `p(S)`. The arrangement of the tuples
inside `S` plays no role. -/
theorem retrainExpect_setMass_lump (t : ℕ) (S : Finset (Fin n)) (g : ℝ → ℝ)
    {p : Fin n → ℝ} (hp : ∑ i, p i = 1) :
    retrainExpect m t (fun q => g (setMass S q)) p =
      retrainExpect m t (fun r => g (r 0)) (twoTypeLaw (setMass S p)) := by
  have hzero : ∀ q : Fin n → ℝ, pushLaw (setReadout S) q 0 = setMass S q := fun q => by
    simp only [pushLaw, setReadout, setMass, ite_eq_left_iff, one_ne_zero, imp_false,
      not_not]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  have hcongr : (fun q => g (setMass S q)) = fun q => g (pushLaw (setReadout S) q 0) :=
    funext fun q => by rw [hzero]
  rw [hcongr, retrainExpect_comp_pushLaw (setReadout S) t (fun r => g (r 0)) p,
    pushLaw_setReadout S hp]

/-- **Equal mass, equal fate.** Two sets of tuples with the same mass, in two laws over any two
tuple spaces, have the same law of mass at every round. A rare arrangement of common atoms and a
single rare tuple of the same mass are lost in exactly the same way. -/
theorem retrainExpect_setMass_eq_of_mass_eq {n' : ℕ} (t : ℕ) (g : ℝ → ℝ)
    {p : Fin n → ℝ} (hp : ∑ i, p i = 1) {p' : Fin n' → ℝ} (hp' : ∑ i, p' i = 1)
    (S : Finset (Fin n)) (S' : Finset (Fin n')) (hmass : setMass S p = setMass S' p') :
    retrainExpect m t (fun q => g (setMass S q)) p =
      retrainExpect m t (fun q => g (setMass S' q)) p' := by
  rw [retrainExpect_setMass_lump t S g hp, retrainExpect_setMass_lump t S' g hp', hmass]

/-! ### Joint structure of order two -/

/-- **The covariance** of two statistics under a law `q`: `E_q[(f - E_q f)(g - E_q g)]`. With
indicators of two slot events it is the linkage disequilibrium `q(A ∩ B) - q(A) q(B)`, the
pairwise joint cumulant. -/
def centralCov (q f g : Fin n → ℝ) : ℝ :=
  lawMean q (fun i => (f i - lawMean q f) * (g i - lawMean q g))

/-- Expanding a product of two shifted statistics, for constant shifts `A` and `B`. -/
theorem lawMean_mul_sub_const (q f g : Fin n → ℝ) (A B : ℝ) :
    lawMean q (fun i => (f i - A) * (g i - B)) =
      lawMean q (fun i => f i * g i) - B * lawMean q f - A * lawMean q g +
        A * B * ∑ i, q i := by
  simp only [lawMean, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- The covariance in raw moments: `E_q[f g] - E_q f · E_q g`, under total mass `1`. -/
theorem centralCov_eq {q : Fin n → ℝ} (hq : ∑ i, q i = 1) (f g : Fin n → ℝ) :
    centralCov q f g = lawMean q (fun i => f i * g i) - lawMean q f * lawMean q g := by
  rw [centralCov, lawMean_mul_sub_const, hq]
  ring

/-- With indicators, the covariance is the linkage disequilibrium `q(A ∩ B) - q(A) q(B)`. -/
theorem centralCov_indicator {q : Fin n → ℝ} (hq : ∑ i, q i = 1) (A B : Finset (Fin n)) :
    centralCov q (fun i => if i ∈ A then 1 else 0) (fun i => if i ∈ B then 1 else 0) =
      setMass (A ∩ B) q - setMass A q * setMass B q := by
  have hind : ∀ C : Finset (Fin n), lawMean q (fun i => if i ∈ C then 1 else 0) = setMass C q :=
    fun C => by
      simp only [lawMean, mul_ite, mul_one, mul_zero, setMass]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [centralCov_eq hq, hind, hind, ← hind (A ∩ B)]
  congr 2
  funext i
  simp only [mem_inter, ite_zero_mul_ite_zero, mul_one]

/-- Shifting the first statistic by a constant does not change the covariance. -/
theorem centralCov_sub_const {q : Fin n → ℝ} (hq : ∑ i, q i = 1) (f g : Fin n → ℝ) (c : ℝ) :
    centralCov q (fun i => f i - c) g = centralCov q f g := by
  simp only [centralCov, lawMean_sub_const hq, sub_sub_sub_cancel_right]

/-- Shifting the second statistic by a constant does not change the covariance. -/
theorem centralCov_sub_const' {q : Fin n → ℝ} (hq : ∑ i, q i = 1) (f g : Fin n → ℝ) (c : ℝ) :
    centralCov q f (fun i => g i - c) = centralCov q f g := by
  simp only [centralCov, lawMean_sub_const hq, sub_sub_sub_cancel_right]

/-- **The mean of a product of two empirical means**, when the first statistic has mean `0`
under `p`: `E[E_{p̂} f · E_{p̂} g] = E_p[f g] / m`. Only the pairs of equal draw positions
contribute. -/
theorem retrain_lawMean_mul (hm : 0 < m) {p : Fin n → ℝ} (hp : ∑ i, p i = 1)
    {f : Fin n → ℝ} (hf : lawMean p f = 0) (g : Fin n → ℝ) :
    ∑ z : Fin m → Fin n, sampleWeight p z *
        (lawMean (sampledMessage z) f * lawMean (sampledMessage z) g) =
      lawMean p (fun i => f i * g i) / m := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hpair : ∀ a b : Fin m, ∑ z : Fin m → Fin n, sampleWeight p z * (f (z a) * g (z b)) =
      if a = b then lawMean p (fun i => f i * g i) else 0 := fun a b => by
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, sum_sampleWeight_apply_one hp a (fun i => f i * g i)]
    · rw [ite_eq_right hab, sum_sampleWeight_apply_two hp hab, hf, zero_mul]
  have hexp : ∀ z : Fin m → Fin n,
      lawMean (sampledMessage z) f * lawMean (sampledMessage z) g =
        (∑ a, ∑ b, f (z a) * g (z b)) / (m : ℝ) ^ 2 := fun z => by
    rw [lawMean_sampledMessage, lawMean_sampledMessage, div_mul_div_comm, sum_mul_sum, sq]
  simp only [hexp, mul_div_assoc', ← sum_div, mul_sum]
  rw [sum_comm, sum_congr rfl fun a _ => sum_comm]
  simp only [hpair, sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

/-- **One round multiplies the covariance by `λ_2 = 1 - 1/m`.** With slot indicators this is the
decay of linkage disequilibrium under drift. -/
theorem retrain_centralCov (hm : 0 < m) {p : Fin n → ℝ} (hp : ∑ i, p i = 1) (f g : Fin n → ℝ) :
    retrainStep m (fun q => centralCov q f g) p = refitEigenvalue m 2 * centralCov p f g := by
  set f₀ : Fin n → ℝ := fun i => f i - lawMean p f with hf₀
  set g₀ : Fin n → ℝ := fun i => g i - lawMean p g with hg₀
  have hf : lawMean p f₀ = 0 := by rw [hf₀, lawMean_sub_const hp, sub_self]
  have hshift : ∀ q : Fin n → ℝ, ∑ i, q i = 1 → centralCov q f g =
      lawMean q (fun i => f₀ i * g₀ i) - lawMean q f₀ * lawMean q g₀ := fun q hq => by
    rw [← centralCov_eq hq, hf₀, hg₀, centralCov_sub_const hq, centralCov_sub_const' hq]
  have hstart : centralCov p f g = lawMean p (fun i => f₀ i * g₀ i) := by
    rw [hshift p hp, hf, zero_mul, sub_zero]
  have hcross := retrain_lawMean_mul hm hp hf g₀
  have hlin := retrain_lawMean hm hp (fun i => f₀ i * g₀ i)
  simp only [retrainStep] at hlin ⊢
  simp only [fun z => hshift (sampledMessage z) (sum_sampledMessage hm z), mul_sub,
    sum_sub_distrib, hlin, hcross, hstart, refitEigenvalue_two hm]
  ring

/-- **`t` rounds multiply the covariance by `λ_2^t`.** -/
theorem retrainExpect_centralCov (hm : 0 < m) (t : ℕ) {p : Fin n → ℝ} (hp : ∑ i, p i = 1)
    (f g : Fin n → ℝ) :
    retrainExpect m t (fun q => centralCov q f g) p =
      refitEigenvalue m 2 ^ t * centralCov p f g :=
  retrainExpect_of_eigen hm (fun _ hq => retrain_centralCov hm hq f g) t hp

/-! ### Joint structure of order three -/

/-- **The joint third central moment** of three statistics under `q`:
`E_q[(f - E_q f)(g - E_q g)(h - E_q h)]`. With indicators of three slot events it is the
three-way joint cumulant, the part of the arrangement that no pair of slots carries. -/
def centralMoment3 (q f g h : Fin n → ℝ) : ℝ :=
  lawMean q (fun i => (f i - lawMean q f) * (g i - lawMean q g) * (h i - lawMean q h))

/-- Expanding a product of three shifted statistics, for constant shifts `A`, `B` and `C`. -/
theorem lawMean_mul_sub_const_three (q f g h : Fin n → ℝ) (A B C : ℝ) :
    lawMean q (fun i => (f i - A) * (g i - B) * (h i - C)) =
      lawMean q (fun i => f i * g i * h i) - A * lawMean q (fun i => g i * h i) -
        B * lawMean q (fun i => f i * h i) - C * lawMean q (fun i => f i * g i) +
          B * C * lawMean q f + A * C * lawMean q g + A * B * lawMean q h -
            A * B * C * ∑ i, q i := by
  simp only [lawMean, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- The joint third central moment in raw moments, under total mass `1`. -/
theorem centralMoment3_eq {q : Fin n → ℝ} (hq : ∑ i, q i = 1) (f g h : Fin n → ℝ) :
    centralMoment3 q f g h =
      lawMean q (fun i => f i * g i * h i) - lawMean q f * lawMean q (fun i => g i * h i) -
        lawMean q g * lawMean q (fun i => f i * h i) -
          lawMean q h * lawMean q (fun i => f i * g i) +
            2 * (lawMean q f * lawMean q g * lawMean q h) := by
  rw [centralMoment3, lawMean_mul_sub_const_three, hq]
  ring

/-- Shifting each statistic by a constant does not change the joint third central moment. -/
theorem centralMoment3_sub_const {q : Fin n → ℝ} (hq : ∑ i, q i = 1) (f g h : Fin n → ℝ)
    (a b c : ℝ) :
    centralMoment3 q (fun i => f i - a) (fun i => g i - b) (fun i => h i - c) =
      centralMoment3 q f g h := by
  simp only [centralMoment3, lawMean_sub_const hq, sub_sub_sub_cancel_right]

/-- **The mean of a product of three empirical means of centred statistics**:
`E[E_{p̂} f · E_{p̂} g · E_{p̂} h] = E_p[f g h] / m²` when `f`, `g`, `h` have mean `0` under `p`.
Only the triples of draw positions that are all equal contribute. -/
theorem retrain_lawMean_mul_three (hm : 0 < m) {p : Fin n → ℝ} (hp : ∑ i, p i = 1)
    {f g h : Fin n → ℝ} (hf : lawMean p f = 0) (hg : lawMean p g = 0) (hh : lawMean p h = 0) :
    ∑ z : Fin m → Fin n, sampleWeight p z * (lawMean (sampledMessage z) f *
        lawMean (sampledMessage z) g * lawMean (sampledMessage z) h) =
      lawMean p (fun i => f i * g i * h i) / (m : ℝ) ^ 2 := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have htriple : ∀ a b c : Fin m,
      ∑ z : Fin m → Fin n, sampleWeight p z * (f (z a) * g (z b) * h (z c)) =
        if a = b ∧ a = c then lawMean p (fun i => f i * g i * h i) else 0 := fun a b c => by
    by_cases hab : a = b
    · subst hab
      by_cases hac : a = c
      · subst hac
        rw [ite_eq_left ⟨rfl, rfl⟩, ← sum_sampleWeight_apply_one hp a]
      · rw [ite_eq_right (by tauto)]
        have h2 := sum_sampleWeight_apply_two hp hac (fun i => f i * g i) h
        simp only [hh, mul_zero] at h2
        exact h2
    · rw [ite_eq_right (by tauto)]
      by_cases hbc : b = c
      · subst hbc
        have h2 := sum_sampleWeight_apply_two hp hab f (fun i => g i * h i)
        simp only [hf, zero_mul] at h2
        simpa only [mul_assoc] using h2
      · by_cases hac : a = c
        · subst hac
          have h2 := sum_sampleWeight_apply_two hp hab (fun i => f i * h i) g
          simp only [hg, mul_zero] at h2
          simpa only [mul_right_comm (f _)] using h2
        · rw [sum_sampleWeight_apply_three hp hab hac hbc, hf, zero_mul, zero_mul]
  have hexp : ∀ z : Fin m → Fin n,
      lawMean (sampledMessage z) f * lawMean (sampledMessage z) g *
          lawMean (sampledMessage z) h =
        (∑ a, ∑ b, ∑ c, f (z a) * g (z b) * h (z c)) / (m : ℝ) ^ 3 := fun z => by
    have hnum : (∑ a, f (z a)) * (∑ b, g (z b)) * (∑ c, h (z c)) =
        ∑ a, ∑ b, ∑ c, f (z a) * g (z b) * h (z c) := by
      rw [sum_mul_sum, sum_mul]
      exact sum_congr rfl fun a _ => sum_mul_sum _ _ _ _
    rw [lawMean_sampledMessage, lawMean_sampledMessage, lawMean_sampledMessage,
      div_mul_div_comm, div_mul_div_comm, hnum]
    ring
  have hsum : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
      (if a = b ∧ a = c then lawMean p (fun i => f i * g i * h i) else 0) =
        m * lawMean p (fun i => f i * g i * h i) := by
    simp [ite_and]
  simp only [hexp, mul_div_assoc', ← sum_div, mul_sum]
  rw [sum_comm, sum_congr rfl fun a _ => sum_comm,
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_comm]
  simp only [htriple, hsum]
  field_simp

/-- **One round multiplies the joint third central moment by `λ_3 = (1 - 1/m)(1 - 2/m)`.** This
is an identity for the mean over runs. It is the classical bias of the sample third central
moment, read for three statistics at once. -/
theorem retrain_centralMoment3 (hm : 0 < m) {p : Fin n → ℝ} (hp : ∑ i, p i = 1)
    (f g h : Fin n → ℝ) :
    retrainStep m (fun q => centralMoment3 q f g h) p =
      refitEigenvalue m 3 * centralMoment3 p f g h := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  set f₀ : Fin n → ℝ := fun i => f i - lawMean p f with hf₀
  set g₀ : Fin n → ℝ := fun i => g i - lawMean p g with hg₀
  set h₀ : Fin n → ℝ := fun i => h i - lawMean p h with hh₀
  have hf : lawMean p f₀ = 0 := by rw [hf₀, lawMean_sub_const hp, sub_self]
  have hg : lawMean p g₀ = 0 := by rw [hg₀, lawMean_sub_const hp, sub_self]
  have hh : lawMean p h₀ = 0 := by rw [hh₀, lawMean_sub_const hp, sub_self]
  have hshift : ∀ q : Fin n → ℝ, ∑ i, q i = 1 →
      centralMoment3 q f g h = centralMoment3 q f₀ g₀ h₀ := fun q hq =>
    (centralMoment3_sub_const hq f g h _ _ _).symm
  set T : ℝ := lawMean p (fun i => f₀ i * g₀ i * h₀ i) with hT
  have hstart : centralMoment3 p f g h = T := by
    rw [hshift p hp, centralMoment3_eq hp, hf, hg, hh]
    ring
  have hlin := retrain_lawMean hm hp (fun i => f₀ i * g₀ i * h₀ i)
  have hc1 := retrain_lawMean_mul hm hp hf (fun i => g₀ i * h₀ i)
  have hc2 := retrain_lawMean_mul hm hp hg (fun i => f₀ i * h₀ i)
  have hc3 := retrain_lawMean_mul hm hp hh (fun i => f₀ i * g₀ i)
  have hc4 := retrain_lawMean_mul_three hm hp hf hg hh
  have hperm : ∀ i, g₀ i * (f₀ i * h₀ i) = f₀ i * g₀ i * h₀ i ∧
      h₀ i * (f₀ i * g₀ i) = f₀ i * g₀ i * h₀ i ∧ f₀ i * (g₀ i * h₀ i) = f₀ i * g₀ i * h₀ i :=
    fun i => ⟨by ring, by ring, by ring⟩
  simp only [fun i => (hperm i).1, fun i => (hperm i).2.1, fun i => (hperm i).2.2] at hc1 hc2 hc3
  simp only [retrainStep] at hlin ⊢
  simp only [fun z => hshift (sampledMessage z) (sum_sampledMessage hm z),
    fun z => centralMoment3_eq (sum_sampledMessage hm z) f₀ g₀ h₀, mul_add, mul_sub,
    sum_add_distrib, sum_sub_distrib, mul_left_comm _ (2 : ℝ), ← mul_sum]
  rw [hlin, hc1, hc2, hc3, hc4, hstart, refitEigenvalue_eq_prod hm]
  simp only [prod_range_succ, prod_range_zero, Nat.cast_zero, Nat.cast_one, zero_div, sub_zero,
    one_mul]
  field_simp
  ring

/-- **`t` rounds multiply the joint third central moment by `λ_3^t`.** -/
theorem retrainExpect_centralMoment3 (hm : 0 < m) (t : ℕ) {p : Fin n → ℝ}
    (hp : ∑ i, p i = 1) (f g h : Fin n → ℝ) :
    retrainExpect m t (fun q => centralMoment3 q f g h) p =
      refitEigenvalue m 3 ^ t * centralMoment3 p f g h :=
  retrainExpect_of_eigen hm (fun _ hq => retrain_centralMoment3 hm hq f g h) t hp

end LeanInterp.SpectralHomogenization
