import LeanInterp.Bridges.KLChainSteganography

/-!
# Bridge: keyed and blind readers, exactly (steganography, result T2, finite core)

A code is hidden with a **key** `v`, drawn from a finite set `K` of keys. Under key `v` each record
follows the stego law `P_v`; without the code it follows the cover law `C`. A **keyed reader**
knows `v` and compares `P_v^⊗n` with `C^⊗n`. A **blind reader** does not know `v`. Averaged over
a uniform key, what it faces is the **key mixture** `(1/|K|) ∑_v P_v^⊗n` against `C^⊗n`
(`keyMixture`).

The second moment `∑ p² / q = 1 + χ²(p ‖ q)` (`secondMoment`) measures how far apart two laws
are, and it bounds total variation: `2 TV(p, q) ≤ √(χ²(p ‖ q))`
(`two_mul_tv_le_sqrt_secondMoment`). Write `⟨P, P'⟩_C = ∑ P P' / C` for the likelihood-ratio
inner product (`lrInner`). The second-moment method of Ingster gives two exact identities.

* **The keyed reader sees the diagonal**: `1 + χ²(P_v^⊗n ‖ C^⊗n) = ⟨P_v, P_v⟩_C^n`
  (`secondMoment_iid`).
* **The blind reader sees the average over two independent keys**:
  `1 + χ²(mixture ‖ C^⊗n) = (1/|K|²) ∑_{v, v'} ⟨P_v, P_{v'}⟩_C^n`
  (`secondMoment_keyMixture`).

So no test on `n` records has key-averaged advantage above `√(χ²(mixture ‖ C^⊗n)) / 2`
(`blindAdvantage_le`, `blindAdvantage_le_lrInner`).

* **An orthogonal codebook divides the blind reader's chi-square by `|K|`**
  (`secondMoment_orthogonalCodebook`). If distinct keys are orthogonal, `⟨P_v, P_{v'}⟩_C = 1`,
  and each key has `⟨P_v, P_v⟩_C = 1 + s`, then the blind chi-square is
  `((1 + s)^n - 1) / |K|`, exactly the keyed chi-square divided by `|K|`. The blind reader stays
  near chance while `(1 + s)^n - 1 ≪ |K|`, that is while `n s ≲ log |K|`. For codes with
  `s ≍ h²` this is the scale `h ≍ √(log K / n)` of the codebook threshold in T2c'.
* **An instance**: three Walsh keys on four cells (`walshCode`, `walshCodebook_nondegenerate`).

With `n = 1` the orthogonal codebook is the finite counterpart of T2e: one record carries a band
only when the repertoire of keys is large. The band in random matrix form (T2b to T2d) is out of
reach here.

## Main declarations

* `lrInner`, `secondMoment`, `keyMixture`, `sum_prod_apply`, `iidLaw_mul_div`.
* `secondMoment_iid`, `secondMoment_keyMixture`, `two_mul_tv_le_sqrt_secondMoment`.
* `keyMixture_isProbabilityVector`, `testMean_keyMixture`, `blindAdvantage_le`,
  `blindAdvantage_le_lrInner`.
* `secondMoment_orthogonalCodebook`, `blindAdvantage_le_orthogonal`.
* `walsh`, `walshCode`, `uniformFour`, `lrInner_walshCode`, `walshCodebook_nondegenerate`.
-/

namespace LeanInterp.Bridges.KLChainSteganography

open Finset Real LeanInterp LeanInterp.DifferentialTreatment

variable {Y : Type*} [Fintype Y] {K : Type*} [Fintype K]

/-! ### Definitions -/

/-- The **likelihood-ratio inner product** of two laws against the cover `C`:
`⟨P, P'⟩_C = ∑_y P(y) P'(y) / C(y)`. For `P = P'` it is `1 + χ²(P ‖ C)`. -/
noncomputable def lrInner (C P P' : Y → ℝ) : ℝ := ∑ y, P y * P' y / C y

/-- The **second moment** of `p` against `q`, `∑_y p(y)² / q(y)`. For probability vectors it is
`1 + χ²(p ‖ q)`. -/
noncomputable def secondMoment (p q : Y → ℝ) : ℝ := ∑ y, p y ^ 2 / q y

/-- The **key mixture**: draw a key uniformly from `K`, then `n` records independently from the
stego law of that key. This is what a reader who does not know the key faces. -/
noncomputable def keyMixture (P : K → Y → ℝ) (n : ℕ) (ys : Fin n → Y) : ℝ :=
  (Fintype.card K : ℝ)⁻¹ * ∑ v, iidLaw (P v) n ys

/-! ### Exact second moments -/

/-- A sum of products over `n`-tuples factorizes: `∑_ys ∏_k f(ys_k) = (∑_y f(y))^n`. -/
theorem sum_prod_apply (f : Y → ℝ) (n : ℕ) :
    ∑ ys : Fin n → Y, ∏ k, f (ys k) = (∑ y, f y) ^ n := by
  have expand := Fintype.prod_sum fun (_ : Fin n) (y : Y) => f y
  simp only [prod_const, card_univ, Fintype.card_fin] at expand
  exact expand.symm

omit [Fintype Y] in
/-- The product of two product laws over a third is the product of the per-record ratios. -/
theorem iidLaw_mul_div (C P P' : Y → ℝ) {n : ℕ} (ys : Fin n → Y) :
    iidLaw P n ys * iidLaw P' n ys / iidLaw C n ys = ∏ k, P (ys k) * P' (ys k) / C (ys k) := by
  rw [iidLaw, iidLaw, iidLaw, ← prod_mul_distrib, ← prod_div_distrib]

/-- **The keyed reader sees the diagonal** (Ingster): the second moment of `n` independent
records is the `n`-th power of the second moment of one, `⟨P, P⟩_C^n`. -/
theorem secondMoment_iid (C P : Y → ℝ) (n : ℕ) :
    secondMoment (iidLaw P n) (iidLaw C n) = lrInner C P P ^ n := by
  simp only [secondMoment, sq, iidLaw_mul_div]
  exact sum_prod_apply (fun y => P y * P y / C y) n

/-- **The blind reader sees two independent keys** (Ingster's second-moment identity). The second
moment of the key mixture against the cover is the average over pairs of keys of
`⟨P_v, P_{v'}⟩_C^n`. -/
theorem secondMoment_keyMixture (C : Y → ℝ) (P : K → Y → ℝ) (n : ℕ) :
    secondMoment (keyMixture P n) (iidLaw C n) =
      (Fintype.card K : ℝ)⁻¹ ^ 2 * ∑ v, ∑ v', lrInner C (P v) (P v') ^ n := by
  have expand : ∀ ys : Fin n → Y, keyMixture P n ys ^ 2 / iidLaw C n ys =
      (Fintype.card K : ℝ)⁻¹ ^ 2 *
        ∑ v, ∑ v', ∏ k, P v (ys k) * P v' (ys k) / C (ys k) := fun ys => by
    rw [keyMixture, mul_pow, sq (∑ v, iidLaw (P v) n ys), sum_mul_sum, mul_div_assoc, sum_div]
    simp only [sum_div, iidLaw_mul_div]
  simp only [secondMoment, expand, ← mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun v' _ => sum_prod_apply (fun y => P v y * P v' y / C y) n

/-- **The second moment bounds total variation**: `2 TV(p, q) ≤ √(χ²(p ‖ q))`, with
`χ²(p ‖ q) = ∑ p² / q - 1`, for probability vectors with `q > 0`. This is Cauchy-Schwarz on
`∑ |p - q| = ∑ (|p - q| / √q) √q`. -/
theorem two_mul_tv_le_sqrt_secondMoment {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (hpos : ∀ y, 0 < q y) :
    2 * totalVariationDist p q ≤ √(secondMoment p q - 1) := by
  have chi : ∑ y, (p y - q y) ^ 2 / q y = secondMoment p q - 1 := by
    have term : ∀ y, (p y - q y) ^ 2 / q y = p y ^ 2 / q y - 2 * p y + q y := fun y => by
      field_simp [(hpos y).ne']
      ring
    simp only [term, sum_add_distrib, sum_sub_distrib, ← mul_sum, hp.2, hq.2, secondMoment]
    ring
  have cauchy : (∑ y, |p y - q y|) ^ 2 ≤ ∑ y, (p y - q y) ^ 2 / q y := by
    have cs := sum_mul_sq_le_sq_mul_sq univ (fun y => |p y - q y| / √(q y)) fun y => √(q y)
    have cancel : ∀ y, |p y - q y| / √(q y) * √(q y) = |p y - q y| := fun y =>
      div_mul_cancel₀ _ (Real.sqrt_pos.2 (hpos y)).ne'
    simp only [cancel, div_pow, sq_abs, fun y => Real.sq_sqrt (hpos y).le, hq.2, mul_one] at cs
    exact cs
  have twice : 2 * totalVariationDist p q = ∑ y, |p y - q y| := by
    rw [totalVariationDist]
    ring
  rw [twice, ← chi, ← Real.sqrt_sq (sum_nonneg fun y _ => abs_nonneg (p y - q y))]
  exact Real.sqrt_le_sqrt cauchy

/-! ### The blind reader's advantage -/

/-- The key mixture of probability vectors is a probability vector. -/
theorem keyMixture_isProbabilityVector [Nonempty K] {P : K → Y → ℝ}
    (hP : ∀ v, IsProbabilityVector (P v)) (n : ℕ) : IsProbabilityVector (keyMixture P n) := by
  have card : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun ys => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (sum_nonneg fun v _ => (iidLaw_isProbabilityVector (hP v) n).1 ys), ?_⟩
  simp only [keyMixture, ← mul_sum]
  rw [sum_comm]
  simp only [fun v => (iidLaw_isProbabilityVector (hP v) n).2, sum_const, card_univ,
    nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ card

/-- A test's mean under the key mixture is the average over keys of its means. -/
theorem testMean_keyMixture (P : K → Y → ℝ) (n : ℕ) (φ : (Fin n → Y) → ℝ) :
    testMean (keyMixture P n) φ =
      (Fintype.card K : ℝ)⁻¹ * ∑ v, testMean (iidLaw (P v) n) φ := by
  simp only [testMean, keyMixture, mul_assoc, sum_mul, ← mul_sum]
  rw [sum_comm]

/-- **No blind test beats the mixture's chi-square** (T2, finite core). For every test on `n`
records with values in `[0, 1]`, its advantage averaged over a uniform key is at most
`√(χ²(mixture ‖ C^⊗n)) / 2`. -/
theorem blindAdvantage_le [Nonempty K] {C : Y → ℝ} {P : K → Y → ℝ}
    (hC : IsProbabilityVector C) (hpos : ∀ y, 0 < C y) (hP : ∀ v, IsProbabilityVector (P v))
    (n : ℕ) {φ : (Fin n → Y) → ℝ} (hφ0 : ∀ ys, 0 ≤ φ ys) (hφ1 : ∀ ys, φ ys ≤ 1) :
    (Fintype.card K : ℝ)⁻¹ * ∑ v, (testMean (iidLaw (P v) n) φ - testMean (iidLaw C n) φ) ≤
      √(secondMoment (keyMixture P n) (iidLaw C n) - 1) / 2 := by
  have card : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hMix := keyMixture_isProbabilityVector hP n
  have hCn := iidLaw_isProbabilityVector hC n
  have average : (Fintype.card K : ℝ)⁻¹ *
      ∑ v, (testMean (iidLaw (P v) n) φ - testMean (iidLaw C n) φ) =
        testMean (keyMixture P n) φ - testMean (iidLaw C n) φ := by
    rw [testMean_keyMixture, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ card, one_mul]
  have tv := power_le_falsePositive_add_tv hMix hCn hφ0 hφ1
  have chi := two_mul_tv_le_sqrt_secondMoment hMix hCn (iidLaw_pos hpos n)
  rw [average]
  linarith

/-- **The blind reader's bound in terms of pairs of keys.** Combining `blindAdvantage_le` with
Ingster's identity, the key-averaged advantage is at most
`√((1/|K|²) ∑_{v, v'} ⟨P_v, P_{v'}⟩_C^n - 1) / 2`. -/
theorem blindAdvantage_le_lrInner [Nonempty K] {C : Y → ℝ} {P : K → Y → ℝ}
    (hC : IsProbabilityVector C) (hpos : ∀ y, 0 < C y) (hP : ∀ v, IsProbabilityVector (P v))
    (n : ℕ) {φ : (Fin n → Y) → ℝ} (hφ0 : ∀ ys, 0 ≤ φ ys) (hφ1 : ∀ ys, φ ys ≤ 1) :
    (Fintype.card K : ℝ)⁻¹ * ∑ v, (testMean (iidLaw (P v) n) φ - testMean (iidLaw C n) φ) ≤
      √((Fintype.card K : ℝ)⁻¹ ^ 2 * ∑ v, ∑ v', lrInner C (P v) (P v') ^ n - 1) / 2 := by
  rw [← secondMoment_keyMixture]
  exact blindAdvantage_le hC hpos hP n hφ0 hφ1

/-! ### Orthogonal codebooks -/

/-- **An orthogonal codebook divides the blind chi-square by `|K|`.** If every key has
`⟨P_v, P_v⟩_C = 1 + s` and distinct keys have `⟨P_v, P_{v'}⟩_C = 1`, then the blind second moment
is `1 + ((1 + s)^n - 1) / |K|`. The keyed second moment is `(1 + s)^n` (`secondMoment_iid`). -/
theorem secondMoment_orthogonalCodebook [Nonempty K] {C : Y → ℝ}
    {P : K → Y → ℝ} {s : ℝ} (diag : ∀ v, lrInner C (P v) (P v) = 1 + s)
    (off : ∀ v v', v ≠ v' → lrInner C (P v) (P v') = 1) (n : ℕ) :
    secondMoment (keyMixture P n) (iidLaw C n) = 1 + ((1 + s) ^ n - 1) / Fintype.card K := by
  classical
  have card : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have entry : ∀ v v', lrInner C (P v) (P v') ^ n =
      1 + if v = v' then (1 + s) ^ n - 1 else 0 := fun v v' => by
    by_cases h : v = v'
    · subst h
      simp only [diag, ↓reduceIte]
      ring
    · simp only [off v v' h, h, ↓reduceIte, one_pow, add_zero]
  have row : ∀ v, ∑ v', lrInner C (P v) (P v') ^ n = Fintype.card K + ((1 + s) ^ n - 1) :=
    fun v => by
      simp only [entry, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
        sum_ite_eq, mem_univ, ↓reduceIte]
  rw [secondMoment_keyMixture]
  simp only [row, sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- **The blind reader against an orthogonal codebook** (T2c', T2e, finite form). Its
key-averaged advantage on `n` records is at most `√(((1 + s)^n - 1) / |K|) / 2`, while the keyed
reader faces the chi-square `(1 + s)^n - 1`. -/
theorem blindAdvantage_le_orthogonal [Nonempty K] {C : Y → ℝ}
    {P : K → Y → ℝ} (hC : IsProbabilityVector C) (hpos : ∀ y, 0 < C y)
    (hP : ∀ v, IsProbabilityVector (P v)) {s : ℝ} (diag : ∀ v, lrInner C (P v) (P v) = 1 + s)
    (off : ∀ v v', v ≠ v' → lrInner C (P v) (P v') = 1) (n : ℕ) {φ : (Fin n → Y) → ℝ}
    (hφ0 : ∀ ys, 0 ≤ φ ys) (hφ1 : ∀ ys, φ ys ≤ 1) :
    (Fintype.card K : ℝ)⁻¹ * ∑ v, (testMean (iidLaw (P v) n) φ - testMean (iidLaw C n) φ) ≤
        √(((1 + s) ^ n - 1) / Fintype.card K) / 2 ∧
      ∀ v, secondMoment (iidLaw (P v) n) (iidLaw C n) - 1 = (1 + s) ^ n - 1 := by
  refine ⟨?_, fun v => by rw [secondMoment_iid, diag]⟩
  have bound := blindAdvantage_le hC hpos hP n hφ0 hφ1
  rwa [secondMoment_orthogonalCodebook diag off, add_sub_cancel_left] at bound

/-! ### An instance: three Walsh keys on four cells -/

/-- The three nonconstant **Walsh patterns** on four cells. Distinct patterns are orthogonal and
each sums to zero. -/
def walsh : Fin 3 → Fin 4 → ℝ :=
  ![![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]]

/-- The uniform cover on four cells. -/
noncomputable def uniformFour : Fin 4 → ℝ := fun _ => 1 / 4

/-- The **Walsh code** with amplitude `h`: under key `v`, cell `y` has probability
`(1 + h w_v(y)) / 4`. -/
noncomputable def walshCode (h : ℝ) (v : Fin 3) (y : Fin 4) : ℝ := (1 + h * walsh v y) / 4

/-- The Walsh keys are orthogonal against the uniform cover:
`⟨P_v, P_{v'}⟩ = 1 + h²` if `v = v'` and `1` otherwise. -/
theorem lrInner_walshCode (h : ℝ) (v v' : Fin 3) :
    lrInner uniformFour (walshCode h v) (walshCode h v') = 1 + if v = v' then h ^ 2 else 0 := by
  fin_cases v <;> fin_cases v' <;>
    simp [lrInner, Fin.sum_univ_four, walshCode, walsh, uniformFour] <;> ring

/-- **Sanity check for the orthogonal codebook.** For an amplitude `h ∈ [-1, 1]` the Walsh codes
are probability vectors, the cover is positive, and the keys meet both hypotheses with
`s = h²`. So with `h ≠ 0` the blind reader's chi-square on `n` records is a third of the keyed
reader's, `((1 + h²)^n - 1) / 3`, and it is positive. -/
theorem walshCodebook_nondegenerate {h : ℝ} (h0 : -1 ≤ h) (h1 : h ≤ 1) (hne : h ≠ 0) (n : ℕ)
    (hn : 0 < n) :
    IsProbabilityVector uniformFour ∧ (∀ y, 0 < uniformFour y) ∧
      (∀ v, IsProbabilityVector (walshCode h v)) ∧
      secondMoment (keyMixture (walshCode h) n) (iidLaw uniformFour n) - 1 =
        ((1 + h ^ 2) ^ n - 1) / 3 ∧
      0 < ((1 + h ^ 2) ^ n - 1) / 3 := by
  have diag : ∀ v, lrInner uniformFour (walshCode h v) (walshCode h v) = 1 + h ^ 2 :=
    fun v => by simp only [lrInner_walshCode, ↓reduceIte]
  have off : ∀ v v', v ≠ v' → lrInner uniformFour (walshCode h v) (walshCode h v') = 1 :=
    fun v v' hvv => by simp only [lrInner_walshCode, hvv, ↓reduceIte, add_zero]
  refine ⟨⟨fun _ => by norm_num [uniformFour], by simp [uniformFour]⟩,
    fun _ => by norm_num [uniformFour], fun v => ⟨fun y => ?_, ?_⟩, ?_, ?_⟩
  · fin_cases v <;> fin_cases y <;> simp [walshCode, walsh] <;> linarith
  · fin_cases v <;> simp [walshCode, walsh, Fin.sum_univ_four] <;> ring
  · rw [secondMoment_orthogonalCodebook diag off, Fintype.card_fin]
    push_cast
    ring
  · have hsq : 0 < h ^ 2 := by positivity
    have grow : 1 < (1 + h ^ 2) ^ n := one_lt_pow₀ (by linarith) hn.ne'
    linarith

end LeanInterp.Bridges.KLChainSteganography
