import LeanInterp.CausalAbstraction.InterventionAlgebra

/-!
# Example 2: interventionals that fix one digit (Geiger et al., Section 2.2)

Example 2 shows that some interventionals that are not hard interventions still form an
intervention algebra. The variables `X₁, …, X_n` take integer values. The interventional that
fixes the `p`-th decimal digit of `X_k` to the digit `q` rewrites the mechanism of `X_k` as

  `I⟨F⟩ = v ↦ F(v) − ((F(v) // 10^p) % 10) · 10^p + q · 10^p`.

It keeps the old mechanism and only changes one digit of its output. The paper claims that these
interventionals, under composition, behave exactly like hard interventions on a signature with
one variable `Y_{k,p}` per pair `(k, p)` and the ten digits as values.

We prove this claim (`isInterventionAlgebra_digits`). Lean's integer division `/` and remainder
`%` round like Python's `//` and `%` for a positive divisor, so the digits of a negative number
are those of its ten's complement (for example, every digit of `-1` is `9`). The proof rests on
three facts about digits.
* Fixing digit `p` makes digit `p` equal to `q` and leaves every other digit alone
  (`digit_setDigit_self`, `digit_setDigit_of_ne`).
* An integer is determined by its digits (`eq_of_digit_eq`).
* So two digit fixes on different digits commute, and a second fix of the same digit erases the
  first. These are the two laws of Definition 16, and the universal property of hard interventions
  (`HardIntervention.lift`) turns them into a map from hard interventions onto the generated
  interventionals. The map is injective because the result can be read off digit by digit
  (`digit_digitRealize`).

## Main declarations

* `digit`, `setDigit`: the `p`-th digit and the rewrite of the paper's formula.
* `digitFix`: the interventional of Example 2.
* `digitRealize`: the map from hard interventions on `Y_{k,p}` to interventionals.
* `isInterventionAlgebra_digits`: Example 2.
-/

namespace CausalAbstraction.Examples.Digits

/-! ## Decimal digits of integers -/

/-- The `p`-th decimal digit of `m`, computed as `(m // 10^p) % 10`. It lies in `0, …, 9`. -/
def digit (p : ℕ) (m : ℤ) : ℤ := m / 10 ^ p % 10

/-- The paper's formula: replace the `p`-th digit of `m` by `q`. -/
def setDigit (p : ℕ) (q : Fin 10) (m : ℤ) : ℤ := m - digit p m * 10 ^ p + (q : ℤ) * 10 ^ p

/-- Powers of ten are positive. -/
theorem pow_ten_pos (p : ℕ) : (0 : ℤ) < 10 ^ p := by positivity

/-- Dividing by `10^p` and then by `10^e` is dividing by `10^(p + e)`. -/
theorem ediv_pow_ediv_pow (m : ℤ) (p e : ℕ) : m / 10 ^ p / 10 ^ e = m / 10 ^ (p + e) := by
  rw [Int.ediv_ediv_of_nonneg (pow_ten_pos p).le, pow_add]

/-- **Digits of a shifted number.** Write a number as `10^p · A + R` with `0 ≤ R < 10^p`. Its
digits below `p` are those of `R`, and its digit `p + e` is digit `e` of `A`. -/
theorem digit_shift_low {p p' : ℕ} (h : p' < p) (A R : ℤ) :
    digit p' (10 ^ p * A + R) = digit p' R := by
  obtain ⟨e, rfl⟩ : ∃ e, p = p' + (e + 1) := ⟨p - p' - 1, by omega⟩
  have hsplit : 10 ^ (p' + (e + 1)) * A + R = R + 10 ^ (e + 1) * A * 10 ^ p' := by ring
  rw [digit, hsplit, Int.add_mul_ediv_right _ _ (pow_ten_pos p').ne', digit, pow_succ,
    show 10 ^ e * 10 * A = (10 ^ e * A) * 10 by ring, Int.add_mul_emod_self_right]

/-- See `digit_shift_low`: the digit `p + e` of `10^p · A + R` is digit `e` of `A`. -/
theorem digit_shift_high (p e : ℕ) (A : ℤ) {R : ℤ} (h0 : 0 ≤ R) (h1 : R < 10 ^ p) :
    digit (p + e) (10 ^ p * A + R) = digit e A := by
  have hdiv : (10 ^ p * A + R) / 10 ^ p = A := by
    rw [show 10 ^ p * A + R = R + A * 10 ^ p by ring,
      Int.add_mul_ediv_right _ _ (pow_ten_pos p).ne', Int.ediv_eq_zero_of_lt h0 h1, zero_add]
  rw [digit, ← ediv_pow_ediv_pow, hdiv, digit]

/-- Every integer is `10^p` times its quotient plus its remainder. -/
theorem decompose (p : ℕ) (m : ℤ) : m = 10 ^ p * (m / 10 ^ p) + m % 10 ^ p :=
  (Int.mul_ediv_add_emod m (10 ^ p)).symm

/-- The remainder by `10^p` lies in `[0, 10^p)`. -/
theorem emod_bounds (p : ℕ) (m : ℤ) : 0 ≤ m % 10 ^ p ∧ m % 10 ^ p < 10 ^ p :=
  ⟨Int.emod_nonneg _ (pow_ten_pos p).ne', Int.emod_lt_of_pos _ (pow_ten_pos p)⟩

/-- A one-digit number `r` contributes nothing to the digits above position `0`. -/
theorem digit_succ_ten_mul_add (e : ℕ) (B : ℤ) {r : ℤ} (h0 : 0 ≤ r) (h1 : r < 10) :
    digit (1 + e) (10 * B + r) = digit e B := by
  have := digit_shift_high 1 e B h0 (by simpa using h1)
  simpa using this

/-- Fixing digit `p` rewrites the quotient by `10^p` as `10 · (A // 10) + q`. -/
theorem setDigit_eq (p : ℕ) (q : Fin 10) (m : ℤ) :
    setDigit p q m = 10 ^ p * (10 * (m / 10 ^ p / 10) + q) + m % 10 ^ p := by
  have hA := Int.mul_ediv_add_emod (m / 10 ^ p) 10
  have hm := decompose p m
  unfold setDigit digit
  linear_combination hm - 10 ^ p * hA

/-- The digit of a number written as `10 · B + r` with one digit `r`, at position `0`. -/
theorem digit_zero_ten_mul_add (B : ℤ) {r : ℤ} (h0 : 0 ≤ r) (h1 : r < 10) :
    digit 0 (10 * B + r) = r := by
  rw [digit, pow_zero, Int.ediv_one, Int.add_comm, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt h0 h1]

/-- A digit lies in `0, …, 9`. -/
theorem digit_bounds (p : ℕ) (m : ℤ) : 0 ≤ digit p m ∧ digit p m < 10 :=
  ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩

/-- **Fixing digit `p` sets digit `p` to `q`.** -/
theorem digit_setDigit_self (p : ℕ) (q : Fin 10) (m : ℤ) : digit p (setDigit p q m) = q := by
  obtain ⟨h0, h1⟩ := emod_bounds p m
  have hshift := digit_shift_high p 0 (10 * (m / 10 ^ p / 10) + q) h0 h1
  rw [add_zero] at hshift
  rw [setDigit_eq, hshift, digit_zero_ten_mul_add _ (by positivity) (by exact_mod_cast q.isLt)]

/-- **Fixing digit `p` leaves every other digit alone.** -/
theorem digit_setDigit_of_ne {p p' : ℕ} (h : p' ≠ p) (q : Fin 10) (m : ℤ) :
    digit p' (setDigit p q m) = digit p' m := by
  obtain ⟨h0, h1⟩ := emod_bounds p m
  have hq0 : (0 : ℤ) ≤ q := by positivity
  have hq1 : (q : ℤ) < 10 := by exact_mod_cast q.isLt
  rw [setDigit_eq]
  conv_rhs => rw [decompose p m]
  rcases Nat.lt_or_gt_of_ne h with hlt | hgt
  · rw [digit_shift_low hlt, digit_shift_low hlt]
  · obtain ⟨e, rfl⟩ : ∃ e, p' = p + (1 + e) := ⟨p' - p - 1, by omega⟩
    have hA := Int.mul_ediv_add_emod (m / 10 ^ p) 10
    obtain ⟨d0, d1⟩ := digit_bounds p m
    rw [digit_shift_high p _ _ h0 h1, digit_shift_high p _ _ h0 h1,
      digit_succ_ten_mul_add e _ hq0 hq1]
    conv_rhs => rw [← hA]
    exact (digit_succ_ten_mul_add e _ d0 d1).symm

/-- If two integers have the same digits, their difference is `10^P` times the difference of
their quotients by `10^P`, for every `P`. -/
theorem sub_eq_pow_mul {a b : ℤ} (h : ∀ p, digit p a = digit p b) (P : ℕ) :
    a - b = 10 ^ P * (a / 10 ^ P - b / 10 ^ P) := by
  induction P with
  | zero => simp
  | succ P ih =>
    have ha := Int.mul_ediv_add_emod (a / 10 ^ P) 10
    have hb := Int.mul_ediv_add_emod (b / 10 ^ P) 10
    have hstep : ∀ x : ℤ, x / 10 ^ P / 10 = x / 10 ^ (P + 1) := fun x ↦ by
      rw [Int.ediv_ediv_of_nonneg (pow_ten_pos P).le, pow_succ]
    rw [hstep] at ha hb
    have hd := h P
    unfold digit at hd
    rw [ih]
    linear_combination 10 ^ P * (hb - ha + hd)

/-- **An integer is determined by its digits.** Two integers with the same digits differ by a
multiple of every power of ten, so they are equal. -/
theorem eq_of_digit_eq {a b : ℤ} (h : ∀ p, digit p a = digit p b) : a = b := by
  have hdvd : (10 : ℤ) ^ (a - b).natAbs ∣ a - b := ⟨_, sub_eq_pow_mul h _⟩
  have hlt : |a - b| < 10 ^ (a - b).natAbs := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Nat.lt_pow_self (by norm_num)
  exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hdvd hlt)

/-- Fixing two different digits, in either order, gives the same number. -/
theorem setDigit_comm {p p' : ℕ} (h : p ≠ p') (q q' : Fin 10) (m : ℤ) :
    setDigit p' q' (setDigit p q m) = setDigit p q (setDigit p' q' m) := by
  apply eq_of_digit_eq
  intro r
  by_cases hr : r = p
  · subst hr
    rw [digit_setDigit_of_ne h, digit_setDigit_self, digit_setDigit_self]
  · by_cases hr' : r = p'
    · subst hr'
      rw [digit_setDigit_self, digit_setDigit_of_ne (Ne.symm h), digit_setDigit_self]
    · rw [digit_setDigit_of_ne hr', digit_setDigit_of_ne hr, digit_setDigit_of_ne hr,
        digit_setDigit_of_ne hr']

/-- Fixing the same digit twice keeps only the second value. -/
theorem setDigit_setDigit (p : ℕ) (q q' : Fin 10) (m : ℤ) :
    setDigit p q' (setDigit p q m) = setDigit p q' m := by
  apply eq_of_digit_eq
  intro r
  by_cases hr : r = p
  · subst hr
    rw [digit_setDigit_self, digit_setDigit_self]
  · rw [digit_setDigit_of_ne hr, digit_setDigit_of_ne hr, digit_setDigit_of_ne hr]

/-! ## The interventionals of Example 2 -/

variable {n : ℕ}

/-- The signature of Example 2: variables `X₁, …, X_n` with integer values. -/
abbrev IntVal (n : ℕ) : Fin n → Type := fun _ ↦ ℤ

/-- **Example 2.** The interventional that fixes the `p`-th digit of `X_k` to `q`. It keeps the
old mechanism of `X_k` and rewrites one digit of its output. Other mechanisms are unchanged. -/
def digitFix (k : Fin n) (p : ℕ) (q : Fin 10) : Interventional (IntVal n) :=
  ⟨fun F X v ↦ if X = k then setDigit p q (F X v) else F X v⟩

/-- Digit fixes on different variables or different digits commute (Definition 16(a)). -/
theorem digitFix_comm {k k' : Fin n} {p p' : ℕ} (h : (k, p) ≠ (k', p')) (q q' : Fin 10) :
    Commute (digitFix k p q) (digitFix k' p' q') := by
  ext F X v
  change (if X = k' then setDigit p' q' (if X = k then setDigit p q (F X v) else F X v)
      else if X = k then setDigit p q (F X v) else F X v) =
    (if X = k then setDigit p q (if X = k' then setDigit p' q' (F X v) else F X v)
      else if X = k' then setDigit p' q' (F X v) else F X v)
  by_cases hk : X = k
  · subst hk
    by_cases hk' : X = k'
    · subst hk'
      simp only [↓reduceIte]
      exact setDigit_comm (fun hp ↦ h (by rw [hp])) q q' _
    · simp only [hk', ↓reduceIte]
  · simp only [hk, ↓reduceIte]

/-- A second fix of the same digit erases the first (Definition 16(b)). -/
theorem digitFix_annihilate (k : Fin n) (p : ℕ) (q q' : Fin 10) :
    digitFix k p q * digitFix k p q' = digitFix k p q' := by
  ext F X v
  change (if X = k then setDigit p q' (if X = k then setDigit p q (F X v) else F X v)
      else if X = k then setDigit p q (F X v) else F X v) =
    (if X = k then setDigit p q' (F X v) else F X v)
  by_cases hk : X = k <;> simp only [hk, ↓reduceIte, setDigit_setDigit]

/-- The signature `Σ*` of Example 2: one variable `Y_{k,p}` for each variable `X_k` and each digit
position `p`. -/
abbrev DigitVar (n : ℕ) := Fin n × ℕ

/-- The values of `Y_{k,p}` are the ten digits. -/
abbrev DigitVal (n : ℕ) : DigitVar n → Type := fun _ ↦ Fin 10

/-- The map from hard interventions on `Σ*` to interventionals. It sends the atomic intervention
`Y_{k,p} := q` to the digit fix of Example 2. It exists by the universal property of hard
interventions, because digit fixes satisfy the two laws of Definition 16. -/
noncomputable def digitRealize : HardIntervention (DigitVal n) →* Interventional (IntVal n) :=
  HardIntervention.lift (g := fun Y q ↦ digitFix Y.1 Y.2 q)
    (fun _ _ hXY _ _ ↦ digitFix_comm hXY _ _)
    (fun _ _ _ ↦ digitFix_annihilate _ _ _ _)

/-- The digit `p` of an integer after the hard intervention `i` on `Σ*`: the digit `i` fixes for
`Y_{k,p}`, or the old digit. -/
def fixedDigit (i : PartialSetting (DigitVal n)) (k : Fin n) (p : ℕ) (m : ℤ) : ℤ :=
  ((i (k, p)).map fun q : Fin 10 ↦ (q : ℤ)).getD (digit p m)

/-- `digit_digitRealize` for a partial setting built from atoms, by induction on how it is
built. -/
theorem digit_digitRealize_of_mem (k : Fin n) (v : TotalSetting (IntVal n)) (p : ℕ)
    {i : PartialSetting (DigitVal n)}
    (hc : i ∈ Submonoid.closure (Set.range fun t : Σ Y, DigitVal n Y ↦
      PartialSetting.single t.1 t.2)) :
    ∀ (hi : i ∈ PartialSetting.finiteSupport) (F : Mechanisms (IntVal n)),
      digit p ((digitRealize ⟨i, hi⟩).apply F k v) = fixedDigit i k p (F k v) := by
  induction hc using Submonoid.closure_induction with
  | mem j hj =>
    obtain ⟨⟨Y, q⟩, rfl⟩ := hj
    intro _ F
    change digit p ((digitRealize (HardIntervention.atom Y q)).apply F k v) =
      fixedDigit (PartialSetting.single Y q) k p (F k v)
    rw [digitRealize, HardIntervention.lift_atom]
    change digit p (if k = Y.1 then setDigit Y.2 q (F k v) else F k v) = _
    by_cases hY : (k, p) = Y
    · subst hY
      simp [fixedDigit, digit_setDigit_self]
    · rw [fixedDigit, PartialSetting.single_ne _ hY, Option.map_none, Option.getD_none]
      split_ifs with hk
      · exact digit_setDigit_of_ne (fun hp ↦ hY (Prod.ext hk hp)) _ _
      · rfl
  | one =>
    intro _ F
    change digit p ((digitRealize 1).apply F k v) = _
    rw [map_one]
    rfl
  | mul j l hj hl ihj ihl =>
    intro _ F
    have hj' := HardIntervention.closure_atoms_le hj
    have hl' := HardIntervention.closure_atoms_le hl
    change digit p ((digitRealize (⟨j, hj'⟩ * ⟨l, hl'⟩)).apply F k v) = _
    rw [map_mul, Interventional.mul_apply, ihl hl', fixedDigit, ihj hj', fixedDigit,
      fixedDigit, PartialSetting.mul_apply]
    cases l (k, p) <;> rfl

/-- **Reading the result digit by digit.** After the interventional named by `i`, the digit `p`
of every output of the mechanism of `X_k` is the digit that `i` fixes for `Y_{k,p}`, or the old
digit if `i` leaves `Y_{k,p}` alone. -/
theorem digit_digitRealize (i : HardIntervention (DigitVal n)) (F : Mechanisms (IntVal n))
    (k : Fin n) (v : TotalSetting (IntVal n)) (p : ℕ) :
    digit p ((digitRealize i).apply F k v) = fixedDigit i.val k p (F k v) :=
  digit_digitRealize_of_mem k v p (HardIntervention.mem_closure_atoms i.val i.property)
    i.property F

/-- The interventionals named by different hard interventions on `Σ*` are different. Two test
mechanisms tell them apart: the constant `0`, all of whose digits are `0`, and the constant `-1`,
all of whose digits are `9`. -/
theorem digitRealize_injective : Function.Injective (digitRealize (n := n)) := by
  intro i j h
  have key : ∀ (m : ℤ) (k : Fin n) (p : ℕ), fixedDigit i.val k p m = fixedDigit j.val k p m := by
    intro m k p
    have := digit_digitRealize i (fun _ _ ↦ m) k (fun _ ↦ 0) p
    rw [h, digit_digitRealize] at this
    exact this.symm
  apply Subtype.ext
  funext ⟨k, p⟩
  have h0 := key 0 k p
  have h9 := key (-1) k p
  have hd0 : digit p 0 = 0 := by simp [digit]
  have hd9 : digit p (-1) = 9 := by
    rw [digit, Int.ediv_eq_neg_one_of_neg_of_le (by norm_num) (by
      have := pow_ten_pos p; omega)]
    rfl
  simp only [fixedDigit, hd0, hd9] at h0 h9
  cases hi : i.val (k, p) <;> cases hj : j.val (k, p) <;> simp only [hi, hj] at h0 h9 ⊢
  · simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some] at h0 h9
    have := Fin.isLt ‹Fin 10›
    omega
  · simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some] at h0 h9
    have := Fin.isLt ‹Fin 10›
    omega
  · simp only [Option.map_some, Option.getD_some] at h0
    exact congrArg some (Fin.ext (by exact_mod_cast h0))

/-- The atoms of Example 2: every digit fix `X_k`, digit `p`, value `q`. -/
def digitAtoms (n : ℕ) : Set (Interventional (IntVal n)) :=
  Set.range fun t : Fin n × ℕ × Fin 10 ↦ digitFix t.1 t.2.1 t.2.2

/-- The image of `digitRealize` is the monoid generated by the digit fixes. -/
theorem mrange_digitRealize :
    MonoidHom.mrange (digitRealize (n := n)) = Submonoid.closure (digitAtoms n) := by
  rw [MonoidHom.mrange_eq_map, ← HardIntervention.closure_atoms_eq_top, MonoidHom.map_mclosure]
  congr 1
  ext I
  constructor
  · rintro ⟨_, ⟨⟨Y, q⟩, rfl⟩, rfl⟩
    rw [digitRealize, HardIntervention.lift_atom]
    exact ⟨(Y.1, Y.2, q), rfl⟩
  · rintro ⟨⟨k, p, q⟩, rfl⟩
    refine ⟨HardIntervention.atom (k, p) q, ⟨⟨(k, p), q⟩, rfl⟩, ?_⟩
    rw [digitRealize, HardIntervention.lift_atom]

/-- **Example 2.** The interventionals that fix single digits, closed under composition (with the
identity), form an intervention algebra. It is isomorphic to the hard interventions on the
signature with one variable `Y_{k,p}` per variable `X_k` and digit position `p`, each taking the
values `0, …, 9`. The digit fix of `X_k` at `p` to `q` corresponds to `Y_{k,p} := q`. -/
theorem isInterventionAlgebra_digits (n : ℕ) :
    IsInterventionAlgebra (Submonoid.closure (digitAtoms n)) := by
  refine ⟨DigitVar n, DigitVal n, ⟨?_⟩⟩
  exact (MulEquiv.ofBijective (digitRealize (n := n)).mrangeRestrict
    ⟨fun i j h ↦ digitRealize_injective (congrArg Subtype.val h),
      MonoidHom.mrangeRestrict_surjective _⟩).trans (MulEquiv.submonoidCongr mrange_digitRealize)

/-- A sanity check of the digit formula: fixing digit `1` of `1234` to `7` gives `1274`, and
fixing digit `0` of `-1` (all nines) to `0` gives `-10`. -/
theorem setDigit_examples : setDigit 1 7 1234 = 1274 ∧ setDigit 0 0 (-1) = -10 := by
  decide

end CausalAbstraction.Examples.Digits
