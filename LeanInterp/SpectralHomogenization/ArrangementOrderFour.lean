import LeanInterp.SpectralHomogenization.ArrangementRefit

/-!
# Order four: the refit eigenfunction that replaces the fourth cumulant

For two and three statistics, the joint cumulant is an exact refit eigenfunction on average
(`retrain_centralCov`, `retrain_centralMoment3`). For four statistics it is not. The classical
repair, from the bias of the sample fourth central moment, subtracts a multiple of the three
pairings of covariances that depends on the number `m` of draws:
`f₄ = 3(m - 1) μ₀₁₂₃ - (2m - 3)(c₀₁ c₂₃ + c₀₂ c₁₃ + c₀₃ c₁₂)`.
We prove that `E f₄(p̂) = λ₄ f₄(p)` with `λ₄ = (1 - 1/m)(1 - 2/m)(1 - 3/m)`.

The proof reduces every term to means of products of empirical means of centred statistics.
The hard one is the fourth moment of the draw sums, `E[S₀ S₁ S₂ S₃] = m μ + m(m - 1) P`. We prove
it by induction on the number of draws, splitting off the first draw. Only draw patterns with no
lone draw contribute: four equal positions, or two equal pairs.

## Main declarations

* `centralMoment4`, `covPairings`, `orderFourStatistic`.
* `drawSum`, `sampleExpect`, `sum_sampleWeight_drawSum_mul`, `sum_sampleWeight_drawSum_four`:
  moments of the draw sums.
* `retrain_lawMean_mul_general`, `retrain_lawMean_mul_mul`, `retrain_lawMean_mul_four`: means of
  products of empirical means.
* `retrain_orderFourStatistic`, `retrainOrderFourEigen`: **`f₄` is a `λ₄` eigenfunction.**
-/

namespace LeanInterp.SpectralHomogenization

open Finset LeanInterp.Homogenization LeanInterp.BehaviorDynamics

variable {n : ℕ}

/-- **The joint fourth central moment** of four statistics under `q`:
`E_q ∏ₖ (fₖ - E_q fₖ)`. -/
def centralMoment4 (q f₀ f₁ f₂ f₃ : Fin n → ℝ) : ℝ :=
  lawMean q (fun i => (f₀ i - lawMean q f₀) * (f₁ i - lawMean q f₁) *
    (f₂ i - lawMean q f₂) * (f₃ i - lawMean q f₃))

/-- **The three pairings of covariances**: `c₀₁ c₂₃ + c₀₂ c₁₃ + c₀₃ c₁₂`. The joint fourth
cumulant is `μ₀₁₂₃` minus this sum. -/
def covPairings (q f₀ f₁ f₂ f₃ : Fin n → ℝ) : ℝ :=
  centralCov q f₀ f₁ * centralCov q f₂ f₃ + centralCov q f₀ f₂ * centralCov q f₁ f₃ +
    centralCov q f₀ f₃ * centralCov q f₁ f₂

/-- **The order-four refit statistic** for `m` draws:
`f₄ = 3(m - 1) μ₀₁₂₃ - (2m - 3)(c₀₁ c₂₃ + c₀₂ c₁₃ + c₀₃ c₁₂)`. It is not a multiple of the
joint fourth cumulant `κ₄ = μ₀₁₂₃ - (c₀₁ c₂₃ + c₀₂ c₁₃ + c₀₃ c₁₂)`. In terms of it,
`f₄ = 3(m - 1) κ₄ + m (c₀₁ c₂₃ + c₀₂ c₁₃ + c₀₃ c₁₂)`. -/
def orderFourStatistic (m : ℕ) (q f₀ f₁ f₂ f₃ : Fin n → ℝ) : ℝ :=
  3 * ((m : ℝ) - 1) * centralMoment4 q f₀ f₁ f₂ f₃ - (2 * m - 3) * covPairings q f₀ f₁ f₂ f₃

/-- **The order-four statistic is a refit eigenfunction** (the target). For every law of total
mass `1` and every four statistics, one round of refitting on `m` draws multiplies `f₄` by `λ₄` on
average. It is the classical identity `E[3(n - 1)m₄ - 3(2n - 3)m₂²] = λ₄ [3(n - 1)μ₄ -
3(2n - 3)μ₂²]` for the sample central moments, read for four statistics. Proved below as
`retrainOrderFourEigen`. -/
def RetrainOrderFourEigen : Prop :=
  ∀ (n m : ℕ), 0 < m → ∀ p : Fin n → ℝ, ∑ i, p i = 1 → ∀ f₀ f₁ f₂ f₃ : Fin n → ℝ,
    retrainStep m (fun q => orderFourStatistic m q f₀ f₁ f₂ f₃) p =
      refitEigenvalue m 4 * orderFourStatistic m p f₀ f₁ f₂ f₃

/-! ### Sums over the draws -/

/-- **The sum of a statistic over the draws** of a sample `z`: `∑ⱼ f(zⱼ)`. The empirical mean
is this sum divided by `m`. -/
def drawSum {m : ℕ} (f : Fin n → ℝ) (z : Fin m → Fin n) : ℝ := ∑ j, f (z j)

/-- **Splitting off the first draw.** A mean over samples of `m + 1` draws is a mean over the
first draw of a mean over the other `m`. -/
theorem sum_sampleWeight_cons {m : ℕ} (p : Fin n → ℝ) (G : (Fin (m + 1) → Fin n) → ℝ) :
    ∑ z, sampleWeight p z * G z =
      ∑ i, p i * ∑ z' : Fin m → Fin n, sampleWeight p z' * G (Fin.cons i z') := by
  have hsplit : ∀ F : (Fin (m + 1) → Fin n) → ℝ,
      ∑ z, F z = ∑ i, ∑ z' : Fin m → Fin n, F (Fin.cons i z') := fun F => by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin n) _ _ fun _ => rfl).symm
  rw [hsplit]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z' _ => ?_
  simp only [sampleWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

/-- **The mean of an observable of the sample** `X(z)` over samples of `m` draws from `p`. -/
def sampleExpect {m : ℕ} (p : Fin n → ℝ) (X : (Fin m → Fin n) → ℝ) : ℝ :=
  ∑ z, sampleWeight p z * X z

/-- The draw sum of a sample with a first draw `i` added. -/
theorem drawSum_cons {m : ℕ} (f : Fin n → ℝ) (i : Fin n) (z' : Fin m → Fin n) :
    drawSum f (Fin.cons i z' : Fin (m + 1) → Fin n) = f i + drawSum f z' := by
  simp only [drawSum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- The empirical mean is the draw sum over `m`. -/
theorem lawMean_sampledMessage_eq_drawSum {m : ℕ} (z : Fin m → Fin n) (f : Fin n → ℝ) :
    lawMean (sampledMessage z) f = drawSum f z / m :=
  lawMean_sampledMessage z f

/-- A constant times a statistic, summed against the law, is the constant times its mean. -/
theorem sum_mul_const_mul (p : Fin n → ℝ) (c : ℝ) (A : Fin n → ℝ) :
    ∑ i, p i * (c * A i) = c * lawMean p A := by
  simp only [lawMean, mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- The mean draw sum is `m` times the mean. -/
theorem sum_sampleWeight_drawSum {p : Fin n → ℝ} (hp : ∑ i, p i = 1) (m : ℕ) (f : Fin n → ℝ) :
    ∑ z : Fin m → Fin n, sampleWeight p z * drawSum f z = m * lawMean p f := by
  simp only [drawSum, mul_sum]
  rw [sum_comm]
  simp only [sum_sampleWeight_apply_one hp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The second moment of draw sums**: `E[S_f S_g] = m E_p[f g]` when `f` has mean `0`. -/
theorem sum_sampleWeight_drawSum_mul {p : Fin n → ℝ} (hp : ∑ i, p i = 1) (m : ℕ)
    {f : Fin n → ℝ} (hf : lawMean p f = 0) (g : Fin n → ℝ) :
    ∑ z : Fin m → Fin n, sampleWeight p z * (drawSum f z * drawSum g z) =
      m * lawMean p (fun i => f i * g i) := by
  induction m with
  | zero => simp [drawSum]
  | succ m ih =>
    have hstep : ∀ i, ∑ z' : Fin m → Fin n, sampleWeight p z' *
        (drawSum f (Fin.cons i z' : Fin (m + 1) → Fin n) *
          drawSum g (Fin.cons i z' : Fin (m + 1) → Fin n)) =
        1 * (f i * g i) + (m * lawMean p g) * f i + (m * lawMean p f) * g i +
          (m * lawMean p (fun i => f i * g i)) * 1 := fun i => by
      have e : ∀ z' : Fin m → Fin n, sampleWeight p z' *
          ((f i + drawSum f z') * (g i + drawSum g z')) =
          f i * g i * sampleWeight p z' + f i * (sampleWeight p z' * drawSum g z') +
            g i * (sampleWeight p z' * drawSum f z') +
              sampleWeight p z' * (drawSum f z' * drawSum g z') := fun z' => by ring
      simp only [drawSum_cons, e, sum_add_distrib, ← mul_sum, sum_sampleWeight hp,
        sum_sampleWeight_drawSum hp, ih]
      ring
    rw [sum_sampleWeight_cons, sum_congr rfl fun i _ => by rw [hstep i]]
    simp only [mul_add, sum_add_distrib, sum_mul_const_mul, hf]
    simp only [lawMean, mul_one] at *
    rw [hp]
    push_cast
    ring

/-- **The fourth moment of draw sums of centred statistics**:
`E[S₀ S₁ S₂ S₃] = m μ + m(m - 1) P`, where `μ = E_p[f₀ f₁ f₂ f₃]` and `P` is the sum of the three
pairings `E_p[f₀f₁] E_p[f₂f₃] + E_p[f₀f₂] E_p[f₁f₃] + E_p[f₀f₃] E_p[f₁f₂]`. Only the draw
patterns with no lone draw contribute: four equal positions, or two equal pairs. -/
theorem sum_sampleWeight_drawSum_four {p : Fin n → ℝ} (hp : ∑ i, p i = 1) (m : ℕ)
    {f₀ f₁ f₂ f₃ : Fin n → ℝ} (h₀ : lawMean p f₀ = 0) (h₁ : lawMean p f₁ = 0)
    (h₂ : lawMean p f₂ = 0) (h₃ : lawMean p f₃ = 0) :
    ∑ z : Fin m → Fin n, sampleWeight p z *
        (drawSum f₀ z * drawSum f₁ z * drawSum f₂ z * drawSum f₃ z) =
      m * lawMean p (fun i => f₀ i * f₁ i * f₂ i * f₃ i) +
        m * (m - 1) * (lawMean p (fun i => f₀ i * f₁ i) * lawMean p (fun i => f₂ i * f₃ i) +
          lawMean p (fun i => f₀ i * f₂ i) * lawMean p (fun i => f₁ i * f₃ i) +
            lawMean p (fun i => f₀ i * f₃ i) * lawMean p (fun i => f₁ i * f₂ i)) := by
  induction m with
  | zero => simp [drawSum]
  | succ m ih =>
    have hstep : ∀ i, ∑ z' : Fin m → Fin n, sampleWeight p z' *
        (drawSum f₀ (Fin.cons i z' : Fin (m + 1) → Fin n) *
          drawSum f₁ (Fin.cons i z' : Fin (m + 1) → Fin n) *
          drawSum f₂ (Fin.cons i z' : Fin (m + 1) → Fin n) *
          drawSum f₃ (Fin.cons i z' : Fin (m + 1) → Fin n)) =
        sampleExpect p (fun z : Fin m → Fin n =>
            drawSum f₀ z * drawSum f₁ z * drawSum f₂ z * drawSum f₃ z) * 1 +
          sampleExpect p (fun z : Fin m → Fin n =>
              drawSum f₁ z * drawSum f₂ z * drawSum f₃ z) * f₀ i +
          sampleExpect p (fun z : Fin m → Fin n =>
              drawSum f₀ z * drawSum f₂ z * drawSum f₃ z) * f₁ i +
          sampleExpect p (fun z : Fin m → Fin n =>
              drawSum f₀ z * drawSum f₁ z * drawSum f₃ z) * f₂ i +
          sampleExpect p (fun z : Fin m → Fin n =>
              drawSum f₀ z * drawSum f₁ z * drawSum f₂ z) * f₃ i +
          sampleExpect p (fun z : Fin m → Fin n => drawSum f₂ z * drawSum f₃ z) * (f₀ i * f₁ i) +
          sampleExpect p (fun z : Fin m → Fin n => drawSum f₁ z * drawSum f₃ z) * (f₀ i * f₂ i) +
          sampleExpect p (fun z : Fin m → Fin n => drawSum f₁ z * drawSum f₂ z) * (f₀ i * f₃ i) +
          sampleExpect p (fun z : Fin m → Fin n => drawSum f₀ z * drawSum f₃ z) * (f₁ i * f₂ i) +
          sampleExpect p (fun z : Fin m → Fin n => drawSum f₀ z * drawSum f₂ z) * (f₁ i * f₃ i) +
          sampleExpect p (fun z : Fin m → Fin n => drawSum f₀ z * drawSum f₁ z) * (f₂ i * f₃ i) +
          sampleExpect p (fun z : Fin m → Fin n => drawSum f₃ z) * (f₀ i * f₁ i * f₂ i) +
          sampleExpect p (fun z : Fin m → Fin n => drawSum f₂ z) * (f₀ i * f₁ i * f₃ i) +
          sampleExpect p (fun z : Fin m → Fin n => drawSum f₁ z) * (f₀ i * f₂ i * f₃ i) +
          sampleExpect p (fun z : Fin m → Fin n => drawSum f₀ z) * (f₁ i * f₂ i * f₃ i) +
          sampleExpect p (fun _ : Fin m → Fin n => 1) * (f₀ i * f₁ i * f₂ i * f₃ i) := fun i => by
      simp only [drawSum_cons, sampleExpect, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun z' _ => by ring
    have hone : sampleExpect p (fun _ : Fin m → Fin n => 1) = 1 := by
      simp only [sampleExpect, mul_one, sum_sampleWeight hp]
    have hlin : ∀ f : Fin n → ℝ, lawMean p f = 0 →
        sampleExpect p (fun z : Fin m → Fin n => drawSum f z) = 0 := fun f hf => by
      simp only [sampleExpect, sum_sampleWeight_drawSum hp, hf, mul_zero]
    have hpair : ∀ f g : Fin n → ℝ, lawMean p f = 0 →
        sampleExpect p (fun z : Fin m → Fin n => drawSum f z * drawSum g z) =
          m * lawMean p (fun i => f i * g i) :=
      fun f g hf => sum_sampleWeight_drawSum_mul hp m hf g
    rw [sum_sampleWeight_cons, sum_congr rfl fun i _ => by rw [hstep i]]
    simp only [mul_add, sum_add_distrib, sum_mul_const_mul, h₀, h₁, h₂, h₃, mul_zero, add_zero,
      hone, hlin f₀ h₀, hlin f₁ h₁, hlin f₂ h₂, hlin f₃ h₃, zero_mul, hpair _ _ h₀, hpair _ _ h₁,
      hpair _ _ h₂]
    have hE4 : sampleExpect p (fun z : Fin m → Fin n =>
        drawSum f₀ z * drawSum f₁ z * drawSum f₂ z * drawSum f₃ z) = _ := ih
    rw [hE4]
    have hconst : lawMean p (fun _ => (1 : ℝ)) = 1 := by simp only [lawMean, mul_one, hp]
    rw [hconst]
    push_cast
    ring

/-! ### Products of empirical means -/

/-- Equal statistics have equal means. -/
theorem lawMean_congr (q : Fin n → ℝ) {a b : Fin n → ℝ} (h : ∀ i, a i = b i) :
    lawMean q a = lawMean q b := by
  simp only [lawMean, h]

/-- The mean is linear: `E_q[a - c b] = E_q a - c E_q b` for a constant `c`. -/
theorem lawMean_sub_const_mul (q a b : Fin n → ℝ) (c : ℝ) :
    lawMean q (fun i => a i - c * b i) = lawMean q a - c * lawMean q b := by
  simp only [lawMean, mul_sub, sum_sub_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-- **The mean of a product of two empirical means**, for any statistics:
`E[E_{p̂} a · E_{p̂} b] = E_p a · E_p b + (E_p[a b] - E_p a · E_p b) / m`. -/
theorem retrain_lawMean_mul_general {m : ℕ} (hm : 0 < m) {p : Fin n → ℝ} (hp : ∑ i, p i = 1)
    (a b : Fin n → ℝ) :
    ∑ z : Fin m → Fin n, sampleWeight p z *
        (lawMean (sampledMessage z) a * lawMean (sampledMessage z) b) =
      lawMean p a * lawMean p b +
        (lawMean p (fun i => a i * b i) - lawMean p a * lawMean p b) / m := by
  set a₀ : Fin n → ℝ := fun i => a i - lawMean p a with ha₀
  have hc : lawMean p a₀ = 0 := by rw [ha₀, lawMean_sub_const hp, sub_self]
  have hsplit : ∀ z : Fin m → Fin n, lawMean (sampledMessage z) a * lawMean (sampledMessage z) b =
      lawMean (sampledMessage z) a₀ * lawMean (sampledMessage z) b +
        lawMean p a * lawMean (sampledMessage z) b := fun z => by
    rw [ha₀, lawMean_sub_const (sum_sampledMessage hm z)]
    ring
  have hcross := retrain_lawMean_mul hm hp hc b
  have hlin := retrain_lawMean hm hp b
  have hab : lawMean p (fun i => a₀ i * b i) =
      lawMean p (fun i => a i * b i) - lawMean p a * lawMean p b := by
    rw [ha₀, show (fun i => (a i - lawMean p a) * b i) =
      fun i => a i * b i - lawMean p a * b i from funext fun i => by ring]
    exact lawMean_sub_const_mul p _ b _
  simp only [retrainStep] at hlin
  simp only [hsplit, mul_add, sum_add_distrib, mul_left_comm (sampleWeight p _) (lawMean p a),
    ← mul_sum, hcross, hlin, hab]
  ring

/-- **The mean of a product of three empirical means, two of them centred**: for `a`, `b` of
mean `0` and any `d`, `E[â b̂ d̂] = E_p d · E_p[a b] / m + (E_p[a b d] - E_p d · E_p[a b]) / m²`. -/
theorem retrain_lawMean_mul_mul {m : ℕ} (hm : 0 < m) {p : Fin n → ℝ} (hp : ∑ i, p i = 1)
    {a b : Fin n → ℝ} (ha : lawMean p a = 0) (hb : lawMean p b = 0) (d : Fin n → ℝ) :
    ∑ z : Fin m → Fin n, sampleWeight p z * (lawMean (sampledMessage z) a *
        lawMean (sampledMessage z) b * lawMean (sampledMessage z) d) =
      lawMean p d * lawMean p (fun i => a i * b i) / m +
        (lawMean p (fun i => a i * b i * d i) - lawMean p d * lawMean p (fun i => a i * b i)) /
          (m : ℝ) ^ 2 := by
  set d₀ : Fin n → ℝ := fun i => d i - lawMean p d with hd₀
  have hc : lawMean p d₀ = 0 := by rw [hd₀, lawMean_sub_const hp, sub_self]
  have hsplit : ∀ z : Fin m → Fin n, lawMean (sampledMessage z) a *
      lawMean (sampledMessage z) b * lawMean (sampledMessage z) d =
      lawMean (sampledMessage z) a * lawMean (sampledMessage z) b * lawMean (sampledMessage z) d₀ +
        lawMean p d * (lawMean (sampledMessage z) a * lawMean (sampledMessage z) b) := fun z => by
    rw [hd₀, lawMean_sub_const (sum_sampledMessage hm z)]
    ring
  have htriple := retrain_lawMean_mul_three hm hp ha hb hc
  have hpair := retrain_lawMean_mul hm hp ha b
  have habd : lawMean p (fun i => a i * b i * d₀ i) =
      lawMean p (fun i => a i * b i * d i) - lawMean p d * lawMean p (fun i => a i * b i) := by
    rw [hd₀, show (fun i => a i * b i * (d i - lawMean p d)) =
      fun i => a i * b i * d i - lawMean p d * (a i * b i) from funext fun i => by ring]
    exact lawMean_sub_const_mul p _ (fun i => a i * b i) _
  simp only [hsplit, mul_add, sum_add_distrib, mul_left_comm (sampleWeight p _) (lawMean p d),
    ← mul_sum, htriple, hpair, habd]
  ring

/-- **The mean of a product of four empirical means of centred statistics**:
`E[f̂₀ f̂₁ f̂₂ f̂₃] = (μ + (m - 1) P) / m³`. -/
theorem retrain_lawMean_mul_four {m : ℕ} (hm : 0 < m) {p : Fin n → ℝ} (hp : ∑ i, p i = 1)
    {f₀ f₁ f₂ f₃ : Fin n → ℝ} (h₀ : lawMean p f₀ = 0) (h₁ : lawMean p f₁ = 0)
    (h₂ : lawMean p f₂ = 0) (h₃ : lawMean p f₃ = 0) :
    ∑ z : Fin m → Fin n, sampleWeight p z * (lawMean (sampledMessage z) f₀ *
        lawMean (sampledMessage z) f₁ * lawMean (sampledMessage z) f₂ *
          lawMean (sampledMessage z) f₃) =
      (lawMean p (fun i => f₀ i * f₁ i * f₂ i * f₃ i) +
        (m - 1) * (lawMean p (fun i => f₀ i * f₁ i) * lawMean p (fun i => f₂ i * f₃ i) +
          lawMean p (fun i => f₀ i * f₂ i) * lawMean p (fun i => f₁ i * f₃ i) +
            lawMean p (fun i => f₀ i * f₃ i) * lawMean p (fun i => f₁ i * f₂ i))) /
          (m : ℝ) ^ 3 := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hsum := sum_sampleWeight_drawSum_four hp m h₀ h₁ h₂ h₃
  simp only [lawMean_sampledMessage_eq_drawSum]
  have hdiv : ∀ z : Fin m → Fin n, sampleWeight p z * (drawSum f₀ z / m * (drawSum f₁ z / m) *
      (drawSum f₂ z / m) * (drawSum f₃ z / m)) = sampleWeight p z * (drawSum f₀ z * drawSum f₁ z *
        drawSum f₂ z * drawSum f₃ z) / (m : ℝ) ^ 4 := fun z => by
    field_simp
  rw [sum_congr rfl fun z _ => hdiv z, ← sum_div, hsum]
  field_simp

/-! ### The fourth central moment in raw moments -/

/-- Expanding a product of four shifted statistics, for constant shifts. -/
theorem lawMean_mul_sub_const_four (q f₀ f₁ f₂ f₃ : Fin n → ℝ) (A B C D : ℝ) :
    lawMean q (fun i => (f₀ i - A) * (f₁ i - B) * (f₂ i - C) * (f₃ i - D)) =
      lawMean q (fun i => f₀ i * f₁ i * f₂ i * f₃ i) -
        A * lawMean q (fun i => f₁ i * f₂ i * f₃ i) - B * lawMean q (fun i => f₀ i * f₂ i * f₃ i) -
        C * lawMean q (fun i => f₀ i * f₁ i * f₃ i) - D * lawMean q (fun i => f₀ i * f₁ i * f₂ i) +
        A * B * lawMean q (fun i => f₂ i * f₃ i) + A * C * lawMean q (fun i => f₁ i * f₃ i) +
        A * D * lawMean q (fun i => f₁ i * f₂ i) + B * C * lawMean q (fun i => f₀ i * f₃ i) +
        B * D * lawMean q (fun i => f₀ i * f₂ i) + C * D * lawMean q (fun i => f₀ i * f₁ i) -
        A * B * C * lawMean q f₃ - A * B * D * lawMean q f₂ - A * C * D * lawMean q f₁ -
        B * C * D * lawMean q f₀ + A * B * C * D * ∑ i, q i := by
  simp only [lawMean, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- Shifting each statistic by a constant does not change the joint fourth central moment. -/
theorem centralMoment4_sub_const {q : Fin n → ℝ} (hq : ∑ i, q i = 1) (f₀ f₁ f₂ f₃ : Fin n → ℝ)
    (a b c d : ℝ) :
    centralMoment4 q (fun i => f₀ i - a) (fun i => f₁ i - b) (fun i => f₂ i - c)
      (fun i => f₃ i - d) = centralMoment4 q f₀ f₁ f₂ f₃ := by
  simp only [centralMoment4, lawMean_sub_const hq, sub_sub_sub_cancel_right]

/-! ### The order-four eigenfunction -/

/-- **One refit round multiplies the order-four statistic by `λ₄`** on average:
`E f₄(p̂) = (1 - 1/m)(1 - 2/m)(1 - 3/m) f₄(p)`, with
`f₄ = 3(m - 1) μ₀₁₂₃ - (2m - 3)(c₀₁ c₂₃ + c₀₂ c₁₃ + c₀₃ c₁₂)`. -/
theorem retrain_orderFourStatistic {m : ℕ} (hm : 0 < m) {p : Fin n → ℝ} (hp : ∑ i, p i = 1)
    (f₀ f₁ f₂ f₃ : Fin n → ℝ) :
    retrainStep m (fun q => orderFourStatistic m q f₀ f₁ f₂ f₃) p =
      refitEigenvalue m 4 * orderFourStatistic m p f₀ f₁ f₂ f₃ := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  set g₀ : Fin n → ℝ := fun i => f₀ i - lawMean p f₀ with hg₀
  set g₁ : Fin n → ℝ := fun i => f₁ i - lawMean p f₁ with hg₁
  set g₂ : Fin n → ℝ := fun i => f₂ i - lawMean p f₂ with hg₂
  set g₃ : Fin n → ℝ := fun i => f₃ i - lawMean p f₃ with hg₃
  have h₀ : lawMean p g₀ = 0 := by rw [hg₀, lawMean_sub_const hp, sub_self]
  have h₁ : lawMean p g₁ = 0 := by rw [hg₁, lawMean_sub_const hp, sub_self]
  have h₂ : lawMean p g₂ = 0 := by rw [hg₂, lawMean_sub_const hp, sub_self]
  have h₃ : lawMean p g₃ = 0 := by rw [hg₃, lawMean_sub_const hp, sub_self]
  have hshift : ∀ q : Fin n → ℝ, ∑ i, q i = 1 →
      orderFourStatistic m q f₀ f₁ f₂ f₃ = orderFourStatistic m q g₀ g₁ g₂ g₃ := fun q hq => by
    simp only [orderFourStatistic, covPairings, hg₀, hg₁, hg₂, hg₃, centralMoment4_sub_const hq,
      centralCov_sub_const hq, centralCov_sub_const' hq]
  set κ₁ : ℝ := 3 * ((m : ℝ) - 1) with hκ₁
  set κ₂ : ℝ := 3 * ((m : ℝ) - 1) + (2 * m - 3) with hκ₂
  set κ₃ : ℝ := 9 * ((m : ℝ) - 1) + 3 * (2 * m - 3) with hκ₃
  set κ₄ : ℝ := 2 * (m : ℝ) - 3 with hκ₄
  -- The order-four statistic of any law, in products of its means of the centred statistics.
  have hraw : ∀ q : Fin n → ℝ, ∑ i, q i = 1 → orderFourStatistic m q g₀ g₁ g₂ g₃ =
      κ₁ * lawMean q (fun i => g₀ i * g₁ i * g₂ i * g₃ i) -
      κ₁ * (lawMean q g₀ * lawMean q (fun i => g₁ i * g₂ i * g₃ i)) -
      κ₁ * (lawMean q g₁ * lawMean q (fun i => g₀ i * g₂ i * g₃ i)) -
      κ₁ * (lawMean q g₂ * lawMean q (fun i => g₀ i * g₁ i * g₃ i)) -
      κ₁ * (lawMean q g₃ * lawMean q (fun i => g₀ i * g₁ i * g₂ i)) +
      κ₂ * (lawMean q g₀ * lawMean q g₁ * lawMean q (fun i => g₂ i * g₃ i)) +
      κ₂ * (lawMean q g₀ * lawMean q g₂ * lawMean q (fun i => g₁ i * g₃ i)) +
      κ₂ * (lawMean q g₀ * lawMean q g₃ * lawMean q (fun i => g₁ i * g₂ i)) +
      κ₂ * (lawMean q g₁ * lawMean q g₂ * lawMean q (fun i => g₀ i * g₃ i)) +
      κ₂ * (lawMean q g₁ * lawMean q g₃ * lawMean q (fun i => g₀ i * g₂ i)) +
      κ₂ * (lawMean q g₂ * lawMean q g₃ * lawMean q (fun i => g₀ i * g₁ i)) -
      κ₃ * (lawMean q g₀ * lawMean q g₁ * lawMean q g₂ * lawMean q g₃) -
      κ₄ * (lawMean q (fun i => g₀ i * g₁ i) * lawMean q (fun i => g₂ i * g₃ i)) -
      κ₄ * (lawMean q (fun i => g₀ i * g₂ i) * lawMean q (fun i => g₁ i * g₃ i)) -
      κ₄ * (lawMean q (fun i => g₀ i * g₃ i) * lawMean q (fun i => g₁ i * g₂ i)) :=
      fun q hq => by
    simp only [orderFourStatistic, covPairings, centralMoment4, lawMean_mul_sub_const_four, hq,
      centralCov_eq hq, hκ₁, hκ₂, hκ₃, hκ₄]
    ring
  have hstart : orderFourStatistic m p f₀ f₁ f₂ f₃ =
      κ₁ * lawMean p (fun i => g₀ i * g₁ i * g₂ i * g₃ i) -
        κ₄ * (lawMean p (fun i => g₀ i * g₁ i) * lawMean p (fun i => g₂ i * g₃ i) +
          lawMean p (fun i => g₀ i * g₂ i) * lawMean p (fun i => g₁ i * g₃ i) +
          lawMean p (fun i => g₀ i * g₃ i) * lawMean p (fun i => g₁ i * g₂ i)) := by
    rw [hshift p hp, hraw p hp, h₀, h₁, h₂, h₃]
    ring
  -- The mean of each product over one refit round.
  have e₁ := retrain_lawMean hm hp (fun i => g₀ i * g₁ i * g₂ i * g₃ i)
  have e₂₀ := retrain_lawMean_mul hm hp h₀ (fun i => g₁ i * g₂ i * g₃ i)
  have e₂₁ := retrain_lawMean_mul hm hp h₁ (fun i => g₀ i * g₂ i * g₃ i)
  have e₂₂ := retrain_lawMean_mul hm hp h₂ (fun i => g₀ i * g₁ i * g₃ i)
  have e₂₃ := retrain_lawMean_mul hm hp h₃ (fun i => g₀ i * g₁ i * g₂ i)
  have e₃₀₁ := retrain_lawMean_mul_mul hm hp h₀ h₁ (fun i => g₂ i * g₃ i)
  have e₃₀₂ := retrain_lawMean_mul_mul hm hp h₀ h₂ (fun i => g₁ i * g₃ i)
  have e₃₀₃ := retrain_lawMean_mul_mul hm hp h₀ h₃ (fun i => g₁ i * g₂ i)
  have e₃₁₂ := retrain_lawMean_mul_mul hm hp h₁ h₂ (fun i => g₀ i * g₃ i)
  have e₃₁₃ := retrain_lawMean_mul_mul hm hp h₁ h₃ (fun i => g₀ i * g₂ i)
  have e₃₂₃ := retrain_lawMean_mul_mul hm hp h₂ h₃ (fun i => g₀ i * g₁ i)
  have e₄ := retrain_lawMean_mul_four hm hp h₀ h₁ h₂ h₃
  have e₅₁ := retrain_lawMean_mul_general hm hp (fun i => g₀ i * g₁ i) (fun i => g₂ i * g₃ i)
  have e₅₂ := retrain_lawMean_mul_general hm hp (fun i => g₀ i * g₂ i) (fun i => g₁ i * g₃ i)
  have e₅₃ := retrain_lawMean_mul_general hm hp (fun i => g₀ i * g₃ i) (fun i => g₁ i * g₂ i)
  simp only [retrainStep] at e₁
  beta_reduce at e₂₀ e₂₁ e₂₂ e₂₃ e₃₀₁ e₃₀₂ e₃₀₃ e₃₁₂ e₃₁₃ e₃₂₃ e₅₁ e₅₂ e₅₃
  -- Every four-fold product is the same statistic `g₀ g₁ g₂ g₃`.
  have r₀ : (fun i => g₀ i * (g₁ i * g₂ i * g₃ i)) =
      fun i => g₀ i * g₁ i * g₂ i * g₃ i := funext fun i => by ring
  have r₁ : (fun i => g₁ i * (g₀ i * g₂ i * g₃ i)) =
      fun i => g₀ i * g₁ i * g₂ i * g₃ i := funext fun i => by ring
  have r₂ : (fun i => g₂ i * (g₀ i * g₁ i * g₃ i)) =
      fun i => g₀ i * g₁ i * g₂ i * g₃ i := funext fun i => by ring
  have r₃ : (fun i => g₃ i * (g₀ i * g₁ i * g₂ i)) =
      fun i => g₀ i * g₁ i * g₂ i * g₃ i := funext fun i => by ring
  have r₀₁ : (fun i => g₀ i * g₁ i * (g₂ i * g₃ i)) =
      fun i => g₀ i * g₁ i * g₂ i * g₃ i := funext fun i => by ring
  have r₀₂ : (fun i => g₀ i * g₂ i * (g₁ i * g₃ i)) =
      fun i => g₀ i * g₁ i * g₂ i * g₃ i := funext fun i => by ring
  have r₀₃ : (fun i => g₀ i * g₃ i * (g₁ i * g₂ i)) =
      fun i => g₀ i * g₁ i * g₂ i * g₃ i := funext fun i => by ring
  have r₁₂ : (fun i => g₁ i * g₂ i * (g₀ i * g₃ i)) =
      fun i => g₀ i * g₁ i * g₂ i * g₃ i := funext fun i => by ring
  have r₁₃ : (fun i => g₁ i * g₃ i * (g₀ i * g₂ i)) =
      fun i => g₀ i * g₁ i * g₂ i * g₃ i := funext fun i => by ring
  have r₂₃ : (fun i => g₂ i * g₃ i * (g₀ i * g₁ i)) =
      fun i => g₀ i * g₁ i * g₂ i * g₃ i := funext fun i => by ring
  rw [r₀] at e₂₀
  rw [r₁] at e₂₁
  rw [r₂] at e₂₂
  rw [r₃] at e₂₃
  rw [r₀₁] at e₃₀₁ e₅₁
  rw [r₀₂] at e₃₀₂ e₅₂
  rw [r₀₃] at e₃₀₃ e₅₃
  rw [r₁₂] at e₃₁₂
  rw [r₁₃] at e₃₁₃
  rw [r₂₃] at e₃₂₃
  simp only [retrainStep, fun z => hshift (sampledMessage z) (sum_sampledMessage hm z),
    fun z => hraw (sampledMessage z) (sum_sampledMessage hm z), mul_add, mul_sub,
    sum_add_distrib, sum_sub_distrib, mul_left_comm (sampleWeight p _) κ₁,
    mul_left_comm (sampleWeight p _) κ₂, mul_left_comm (sampleWeight p _) κ₃,
    mul_left_comm (sampleWeight p _) κ₄, ← mul_sum]
  rw [e₁, e₂₀, e₂₁, e₂₂, e₂₃, e₃₀₁, e₃₀₂, e₃₀₃, e₃₁₂, e₃₁₃, e₃₂₃, e₄, e₅₁, e₅₂, e₅₃, hstart,
    refitEigenvalue_eq_prod hm, hκ₁, hκ₂, hκ₃, hκ₄]
  simp only [prod_range_succ, prod_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    zero_div, sub_zero, one_mul]
  field_simp
  ring

/-- **The order-four statistic is a refit eigenfunction**: the open target holds. -/
theorem retrainOrderFourEigen : RetrainOrderFourEigen :=
  fun _ _ hm _ hp f₀ f₁ f₂ f₃ => retrain_orderFourStatistic hm hp f₀ f₁ f₂ f₃

end LeanInterp.SpectralHomogenization
