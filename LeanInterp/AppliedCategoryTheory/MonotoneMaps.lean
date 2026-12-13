import LeanInterp.AppliedCategoryTheory.PregroupCategory

/-!
# Example 3.4: monotone unbounded maps on the integers form a pregroup

Bradley, *What is applied category theory?*, Example 3.4 (after Lambek). Take all monotone maps
`f : ℤ → ℤ` that are unbounded above and below. Order them pointwise and multiply by
composition, `f · g = f ∘ g`. The left and right duals are

* `fˡ n = min {m | n ≤ f m}`,
* `fʳ n = max {m | f m ≤ n}`.

Both are Galois connections: `fˡ n ≤ m ↔ n ≤ f m` and `f n ≤ m ↔ n ≤ fʳ m`. The four pregroup
inequalities are the unit and counit inequalities of these two Galois connections.

For the doubling map `f m = 2 m` the paper computes `fˡ n = ⌊(n + 1) / 2⌋` and
`fʳ n = ⌊n / 2⌋`. We prove both closed forms and the paper's even and odd cases.

"Unbounded" must mean unbounded both above and below. Otherwise the minimum may not exist:
for `f m = max m 0` the set `{m | 0 ≤ f m}` is all of `ℤ` (`maxZero_set_eq_univ`).

Main declarations:

* `MonoUnbounded`: the carrier set of Example 3.4.
* `MonoUnbounded.lowerAdjoint`, `MonoUnbounded.upperAdjoint`: the formulas for `fˡ` and `fʳ`.
* `MonoUnbounded.gc_lowerAdjoint`, `MonoUnbounded.gc_upperAdjoint`: the two Galois connections.
* `MonoUnbounded.instPregroup`: Example 3.4, the pregroup.
* `MonoUnbounded.leftDual_double`, `MonoUnbounded.rightDual_double`: the closed forms.
* `MonoUnbounded.not_double_mul_succ_le`: there is no arrow from `double * succ` to
  `succ * double`.
* `MonoUnbounded.no_braiding`, `MonoUnbounded.no_symmetricCategory`: so the compact closed
  category of this pregroup has no braiding, and in particular no symmetric structure.
-/

/-- **The carrier of Example 3.4**: monotone maps `ℤ → ℤ` that are unbounded above and below. -/
@[ext]
structure MonoUnbounded where
  /-- The underlying map. -/
  toFun : ℤ → ℤ
  /-- The map is monotone. -/
  monotone' : Monotone toFun
  /-- The map is unbounded above: every `n` lies below some value. -/
  unbounded_above : ∀ n, ∃ m, n ≤ toFun m
  /-- The map is unbounded below: every `n` lies above some value. -/
  unbounded_below : ∀ n, ∃ m, toFun m ≤ n

namespace MonoUnbounded

/-- Apply an element of `MonoUnbounded` as a function. -/
instance : CoeFun MonoUnbounded (fun _ => ℤ → ℤ) := ⟨toFun⟩

variable (f g : MonoUnbounded)

/-! ### The left dual `fˡ n = min {m | n ≤ f m}` -/

/-- The set `{m | n ≤ f m}` is nonempty, because `f` is unbounded above. -/
theorem lowerSet_nonempty (n : ℤ) : {m | n ≤ f m}.Nonempty := f.unbounded_above n

/-- The set `{m | n ≤ f m}` is bounded below, because `f` is unbounded below. -/
theorem lowerSet_bddBelow (n : ℤ) : BddBelow {m | n ≤ f m} := by
  obtain ⟨m₀, hm₀⟩ := f.unbounded_below (n - 1)
  refine ⟨m₀, fun m hm => ?_⟩
  by_contra hlt
  have : f m ≤ f m₀ := f.monotone' (not_le.1 hlt).le
  change n ≤ f m at hm
  omega

/-- **The left dual of Example 3.4**: `fˡ n = min {m | n ≤ f m}`. -/
noncomputable def lowerAdjoint (n : ℤ) : ℤ := sInf {m | n ≤ f m}

/-- **The Galois connection `(fˡ, f)`** (margin of Example 3.4): `fˡ n ≤ m ↔ n ≤ f m`. -/
theorem gc_lowerAdjoint : GaloisConnection f.lowerAdjoint f := by
  intro n m
  constructor
  · intro h
    exact (Int.csInf_mem (f.lowerSet_nonempty n) (f.lowerSet_bddBelow n)).trans
      (f.monotone' h)
  · intro h
    exact csInf_le (f.lowerSet_bddBelow n) h

/-! ### The right dual `fʳ n = max {m | f m ≤ n}` -/

/-- The set `{m | f m ≤ n}` is nonempty, because `f` is unbounded below. -/
theorem upperSet_nonempty (n : ℤ) : {m | f m ≤ n}.Nonempty := f.unbounded_below n

/-- The set `{m | f m ≤ n}` is bounded above, because `f` is unbounded above. -/
theorem upperSet_bddAbove (n : ℤ) : BddAbove {m | f m ≤ n} := by
  obtain ⟨m₀, hm₀⟩ := f.unbounded_above (n + 1)
  refine ⟨m₀, fun m hm => ?_⟩
  by_contra hlt
  have : f m₀ ≤ f m := f.monotone' (not_le.1 hlt).le
  change f m ≤ n at hm
  omega

/-- **The right dual of Example 3.4**: `fʳ n = max {m | f m ≤ n}`. -/
noncomputable def upperAdjoint (n : ℤ) : ℤ := sSup {m | f m ≤ n}

/-- **The Galois connection `(f, fʳ)`** (margin of Example 3.4): `f n ≤ m ↔ n ≤ fʳ m`. -/
theorem gc_upperAdjoint : GaloisConnection f f.upperAdjoint := by
  intro n m
  constructor
  · intro h
    exact le_csSup (f.upperSet_bddAbove m) h
  · intro h
    exact (f.monotone' h).trans (Int.csSup_mem (f.upperSet_nonempty m) (f.upperSet_bddAbove m))

/-! ### The duals are again monotone and unbounded -/

/-- `fˡ` is monotone, unbounded above and unbounded below. -/
noncomputable def leftDual : MonoUnbounded where
  toFun := f.lowerAdjoint
  monotone' := f.gc_lowerAdjoint.monotone_l
  unbounded_above n := by
    refine ⟨f (n - 1) + 1, ?_⟩
    by_contra h
    have h' : f.lowerAdjoint (f (n - 1) + 1) ≤ n - 1 := by omega
    have := (f.gc_lowerAdjoint _ _).1 h'
    omega
  unbounded_below n := ⟨f n, (f.gc_lowerAdjoint _ _).2 le_rfl⟩

/-- `fʳ` is monotone, unbounded above and unbounded below. -/
noncomputable def rightDual : MonoUnbounded where
  toFun := f.upperAdjoint
  monotone' := f.gc_upperAdjoint.monotone_u
  unbounded_above n := ⟨f n, (f.gc_upperAdjoint _ _).1 le_rfl⟩
  unbounded_below n := by
    refine ⟨f (n + 1) - 1, ?_⟩
    by_contra h
    have h' : n + 1 ≤ f.upperAdjoint (f (n + 1) - 1) := by omega
    have := (f.gc_upperAdjoint _ _).2 h'
    omega

/-! ### The pregroup -/

/-- Composition `f · g = f ∘ g`. A composite of monotone unbounded maps is monotone and
unbounded. -/
instance : Mul MonoUnbounded where
  mul f g :=
    { toFun := f ∘ g
      monotone' := f.monotone'.comp g.monotone'
      unbounded_above := fun n => by
        obtain ⟨k, hk⟩ := f.unbounded_above n
        obtain ⟨m, hm⟩ := g.unbounded_above k
        exact ⟨m, hk.trans (f.monotone' hm)⟩
      unbounded_below := fun n => by
        obtain ⟨k, hk⟩ := f.unbounded_below n
        obtain ⟨m, hm⟩ := g.unbounded_below k
        exact ⟨m, (f.monotone' hm).trans hk⟩ }

/-- The identity map `id_ℤ`, the monoidal unit. -/
instance : One MonoUnbounded where
  one :=
    { toFun := id
      monotone' := monotone_id
      unbounded_above := fun n => ⟨n, le_rfl⟩
      unbounded_below := fun n => ⟨n, le_rfl⟩ }

/-- The product is composition: `(f g) n = f (g n)`. -/
@[simp] theorem mul_apply (n : ℤ) : (f * g) n = f (g n) := rfl

/-- The unit is the identity map. -/
@[simp] theorem one_apply (n : ℤ) : (1 : MonoUnbounded) n = n := rfl

/-- The left dual applies the formula `min {m | n ≤ f m}`. -/
@[simp] theorem leftDual_apply (n : ℤ) : f.leftDual n = f.lowerAdjoint n := rfl

/-- The right dual applies the formula `max {m | f m ≤ n}`. -/
@[simp] theorem rightDual_apply (n : ℤ) : f.rightDual n = f.upperAdjoint n := rfl

/-- The pointwise order: `f ≤ g` when `f n ≤ g n` for all `n`. -/
instance : PartialOrder MonoUnbounded :=
  PartialOrder.lift (fun f : MonoUnbounded => (f : ℤ → ℤ)) fun _ _ h => MonoUnbounded.ext h

/-- The order is pointwise. -/
theorem le_def : f ≤ g ↔ ∀ n, f n ≤ g n := Iff.rfl

/-- Composition and the identity make a monoid. -/
instance : Monoid MonoUnbounded where
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

/-- **Example 3.4.** Monotone unbounded maps `ℤ → ℤ`, with the pointwise order, composition,
the identity, and the duals `fˡ n = min {m | n ≤ f m}` and `fʳ n = max {m | f m ≤ n}`, form a
pregroup. Each of the four pregroup inequalities is a unit or counit of one of the two Galois
connections. -/
noncomputable instance instPregroup : Pregroup MonoUnbounded where
  mul_le_mul_left h a n := a.monotone' (h n)
  mul_le_mul_right h a n := h (a n)
  leftDual := leftDual
  rightDual := rightDual
  leftDual_mul_le p n := p.gc_lowerAdjoint.l_u_le n
  le_mul_leftDual p n := p.gc_lowerAdjoint.le_u_l n
  mul_rightDual_le p n := p.gc_upperAdjoint.l_u_le n
  le_rightDual_mul p n := p.gc_upperAdjoint.le_u_l n

/-! ### The doubling map -/

/-- The doubling map `f m = 2 m` of Example 3.4. -/
def double : MonoUnbounded where
  toFun m := 2 * m
  monotone' _ _ h := by simpa using h
  unbounded_above n := ⟨max n 0, by omega⟩
  unbounded_below n := ⟨min n 0, by omega⟩

/-- Doubling sends `m` to `2 m`. -/
@[simp] theorem double_apply (m : ℤ) : double m = 2 * m := rfl

/-- **Closed form of the left dual of doubling**: `fˡ n = ⌊(n + 1) / 2⌋`. Integer division by
a positive number rounds down, so `(n + 1) / 2` is the floor. -/
theorem leftDual_double (n : ℤ) : (double)ˡ n = (n + 1) / 2 := by
  have gc : GaloisConnection (fun n : ℤ => (n + 1) / 2) double := fun n m => by
    simp only [double_apply]
    omega
  exact double.gc_lowerAdjoint.l_unique gc fun _ => rfl

/-- **Closed form of the right dual of doubling**: `fʳ n = ⌊n / 2⌋`. -/
theorem rightDual_double (n : ℤ) : (double)ʳ n = n / 2 := by
  have gc : GaloisConnection double (fun n : ℤ => n / 2) := fun n m => by
    simp only [double_apply]
    omega
  exact double.gc_upperAdjoint.u_unique gc fun _ => rfl

/-- The paper's case split for `fˡ`: `n / 2` for even `n` and `(n + 1) / 2` for odd `n`. -/
theorem leftDual_double_cases (n : ℤ) :
    (Even n → 2 * (double)ˡ n = n) ∧ (Odd n → 2 * (double)ˡ n = n + 1) := by
  rw [leftDual_double]
  constructor
  · rintro ⟨k, rfl⟩
    omega
  · rintro ⟨k, rfl⟩
    omega

/-- The paper's case split for `fʳ`: `n / 2` for even `n` and `(n - 1) / 2` for odd `n`. -/
theorem rightDual_double_cases (n : ℤ) :
    (Even n → 2 * (double)ʳ n = n) ∧ (Odd n → 2 * (double)ʳ n = n - 1) := by
  rw [rightDual_double]
  constructor
  · rintro ⟨k, rfl⟩
    omega
  · rintro ⟨k, rfl⟩
    omega

/-- The pregroup inequalities for doubling, in closed form: `⌊(2 n + 1) / 2⌋ ≤ n`,
`n ≤ 2 ⌊(n + 1) / 2⌋`, `2 ⌊n / 2⌋ ≤ n` and `n ≤ ⌊2 n / 2⌋`. -/
theorem double_pregroup_inequalities (n : ℤ) :
    (2 * n + 1) / 2 ≤ n ∧ n ≤ 2 * ((n + 1) / 2) ∧ 2 * (n / 2) ≤ n ∧ n ≤ 2 * n / 2 := by
  omega

/-! ### The pregroup has no braiding -/

/-- The successor map `m ↦ m + 1`. -/
def succ : MonoUnbounded where
  toFun m := m + 1
  monotone' _ _ h := by simpa using h
  unbounded_above n := ⟨n, by omega⟩
  unbounded_below n := ⟨n - 1, by omega⟩

/-- **No arrow `f g → g f`** for `f` doubling and `g` the successor: `2 (m + 1) ≤ 2 m + 1` fails
at `m = 0`. -/
theorem not_double_mul_succ_le : ¬ double * succ ≤ succ * double := fun h => by
  have h0 : (2 : ℤ) * (0 + 1) ≤ 2 * 0 + 1 := h 0
  omega

/-- The earlier name of `not_double_mul_succ_le`. It states one missing arrow, not the absence of a
symmetric structure; that is `no_symmetricCategory`. -/
@[deprecated not_double_mul_succ_le (since := "2026-12-12")]
alias not_symmetric := not_double_mul_succ_le

open CategoryTheory in
/-- **Example 3.4 has no braiding.** View the pregroup as its thin monoidal category
(`Pregroup.monoidalCategory`). A braiding would give an isomorphism `f g ≅ g f` for every pair,
so in particular an arrow `double * succ ⟶ succ * double`, which does not exist. -/
theorem no_braiding : IsEmpty (BraidedCategory MonoUnbounded) :=
  ⟨fun B => not_double_mul_succ_le (leOfHom (B.braiding double succ).hom)⟩

open CategoryTheory in
/-- **Example 3.4 is not a symmetric compact closed category** (Section 3.2). A symmetric
structure is a braiding with an extra axiom, and there is no braiding (`no_braiding`). -/
theorem no_symmetricCategory : IsEmpty (SymmetricCategory MonoUnbounded) :=
  ⟨fun S => no_braiding.false S.toBraidedCategory⟩

/-! ### Unbounded in both directions -/

/-- **Why "unbounded" means both directions.** For `f m = max m 0`, which is monotone and
unbounded above only, the set `{m | 0 ≤ f m}` is all of `ℤ`. It has no minimum, so the left dual
formula of Example 3.4 is undefined. -/
theorem maxZero_set_eq_univ : {m : ℤ | 0 ≤ max m 0} = Set.univ :=
  Set.eq_univ_of_forall fun x => show 0 ≤ max x 0 from le_max_right _ _

/-- The set of the previous theorem is not bounded below. -/
theorem maxZero_set_not_bddBelow : ¬ BddBelow {m : ℤ | 0 ≤ max m 0} := by
  rw [maxZero_set_eq_univ]
  rintro ⟨b, hb⟩
  have := hb (Set.mem_univ (b - 1))
  omega

end MonoUnbounded
