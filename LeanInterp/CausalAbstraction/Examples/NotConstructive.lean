import LeanInterp.CausalAbstraction.BijectiveTranslation
import LeanInterp.CausalAbstraction.ConstructiveAbstraction

/-!
# An exact transformation that is not a constructive abstraction (Geiger et al., Remark 34)

Remark 34 says that some exact transformations are not constructive abstractions, even when
only hard interventions are allowed. The paper cites examples of Beckers and Halpern (2019). This
file gives a small example of its own.

The low-level model `L` has one variable `X` with four values. The high-level model `H` has two
Boolean variables `A` and `B`. The map `τ` reads the two bits of `X`. The low-level interventions
are all hard interventions on `L`: do nothing, or fix `X`. The high-level interventions are do
nothing, or fix both bits. Translating hard interventions respects composition and is injective,
so the high-level interventions form an intervention algebra. The map `ω` sends `X := x` to "fix
both bits to the bits of `x`".

All conditions of Definition 25 hold (`exact_not_constructive`). Yet no alignment from `L` to `H`
exists at all: an alignment needs two disjoint non-empty cells, one per high-level variable, and
`L` has a single variable (`isEmpty_alignment`). So `H` is not a constructive abstraction of `L`
under any alignment.

## Main declarations

* `lowModel`, `highModel`: the two models.
* `tau`: the map on settings, which reads the two bits.
* `pairAlgebra`: the high-level interventions that fix both bits or nothing.
* `omega`: the map on interventions.
* `isEmpty_alignment`: no alignment from `L` to `H` exists.
* `exact_not_constructive`: Remark 34.
-/

namespace CausalAbstraction.Examples.NotConstructive

/-! ## The two signatures and the translation -/

/-- The low-level signature: one variable with four values. -/
abbrev LowVal : Unit → Type := fun _ ↦ Fin 4

/-- The high-level signature: two Boolean variables, indexed by `false` (`A`) and `true` (`B`). -/
abbrev HighVal : Bool → Type := fun _ ↦ Bool

/-- The two bits of a number below four: bit `0` for `A`, bit `1` for `B`. -/
def decode (x : Fin 4) (b : Bool) : Bool := (x : ℕ).testBit (if b then 1 else 0)

/-- The number below four with the given two bits. -/
def encode (w : Bool → Bool) : Fin 4 := ⟨(if w false then 1 else 0) + (if w true then 2 else 0),
  by split_ifs <;> decide⟩

/-- Reading the bits of the number with given bits gives those bits back. -/
theorem decode_encode (w : Bool → Bool) : decode (encode w) = w := by
  revert w; decide

/-- Two numbers below four with the same bits are equal. -/
theorem decode_injective : Function.Injective decode := by decide

/-- The number `0` has both bits off. -/
theorem decode_zero : decode 0 = fun _ ↦ false := by
  funext b; cases b <;> rfl

/-- **The map `τ`**: read the two bits of `X`. -/
def tau (v : TotalSetting LowVal) : Option (TotalSetting HighVal) := some (decode (v ()))

/-! ## The two models -/

/-- **The low-level model `L`**: `X` defaults to `0`. -/
def lowModel : CausalModel LowVal := ⟨fun _ _ ↦ 0⟩

/-- **The high-level model `H`**: both bits default to `false`. -/
def highModel : CausalModel HighVal := ⟨fun _ _ ↦ false⟩

/-- Under a hard intervention `s`, the only solution of `L` is the fixed value, or `0`. -/
theorem lowModel_solutions (s : PartialSetting LowVal) :
    (lowModel.intervene (hard s)).solutions = {fun _ ↦ (s ()).getD 0} := by
  ext v
  rw [mem_solutions_hard, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hagree, heq⟩
    funext u
    cases hs : s () with
    | none => exact heq () hs
    | some x => exact hagree () x hs
  · rintro rfl
    refine ⟨fun u x hx ↦ by simp [hx], fun u hu ↦ by simp [hu, lowModel]⟩

/-! ## The interventions -/

/-- Translate a low-level hard intervention into a high-level one: fixing `X := x` becomes fixing
both bits to the bits of `x`. -/
def toHigh (s : PartialSetting LowVal) : PartialSetting HighVal :=
  fun b ↦ (s ()).map fun x ↦ decode x b

/-- `toHigh` as a monoid map: it respects composition of hard interventions. -/
def toHighHom : PartialSetting LowVal →* PartialSetting HighVal where
  toFun := toHigh
  map_one' := rfl
  map_mul' s t := by
    funext b
    simp only [toHigh, PartialSetting.mul_apply]
    cases t () <;> cases s () <;> rfl

/-- Different low-level hard interventions translate to different high-level ones. -/
theorem toHigh_injective : Function.Injective toHigh := by
  intro s t h
  funext u
  obtain ⟨⟩ := u
  -- bit `A` of the translations is fixed on one side exactly when it is fixed on the other
  have hA := congrFun h false
  cases hs : s () with
  | none => cases ht : t () <;> simp_all [toHigh]
  | some x =>
    cases ht : t () with
    | none => simp [toHigh, hs, ht] at hA
    | some y =>
      have hbits : decode x = decode y := funext fun b ↦ by
        simpa [toHigh, hs, ht] using congrFun h b
      rw [decode_injective hbits]

/-- Under the translated intervention, the only solution of `H` is the bits of the fixed value, or
both bits off. -/
theorem highModel_solutions (s : PartialSetting LowVal) :
    (highModel.intervene (hard (toHigh s))).solutions = {decode ((s ()).getD 0)} := by
  ext w
  rw [mem_solutions_hard, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hagree, heq⟩
    funext b
    cases hs : s () with
    | none =>
      rw [heq b (by simp [toHigh, hs])]
      simp [highModel, decode_zero]
    | some x => exact hagree b _ (by simp [toHigh, hs])
  · rintro rfl
    refine ⟨fun b y hy ↦ ?_, fun b hb ↦ ?_⟩
    · cases hs : s () <;> simp_all [toHigh]
    · cases hs : s () <;> simp_all [toHigh, highModel, decode_zero]

/-- The high-level interventions: fix both bits, or do nothing. They are the translations of the
low-level hard interventions. -/
def pairAlgebra : Subsemigroup (Interventional HighVal) :=
  (MonoidHom.mrange
    (hardHom.comp (toHighHom.comp (PartialSetting.finiteSupport (Val := LowVal)).subtype))
    ).toSubsemigroup

/-- **The map `ω`**: the hard intervention `s` on `L` goes to its translation on `H`. -/
noncomputable def omega : Interventional LowVal → Option (Interventional HighVal) :=
  syntaxMap {s : PartialSetting LowVal | s.support.Finite} hard fun s ↦ hard (toHigh s)

/-! ## Remark 34 -/

/-- No alignment from `L` to `H` exists: the two high-level variables need two disjoint non-empty
cells, and `L` has only one variable. -/
theorem isEmpty_alignment : IsEmpty (Alignment LowVal HighVal) := by
  refine ⟨fun A ↦ ?_⟩
  obtain ⟨u, hu⟩ := A.cell_nonempty false
  obtain ⟨u', hu'⟩ := A.cell_nonempty true
  rw [Subsingleton.elim u' u, hu] at hu'
  exact Bool.false_ne_true (Option.some_injective _ hu')

/-- **Remark 34.** `H` is an exact transformation of `L` under `(τ, ω)`, in the full sense of
Definition 25, with all hard interventions on `L` and the pair interventions on `H`. Yet there is
no alignment from `L` to `H` at all, so `H` is not a constructive abstraction of `L` under any
alignment. -/
theorem exact_not_constructive :
    IsExactTransformation lowModel highModel (hardAlgebra LowVal) pairAlgebra tau omega ∧
      IsEmpty (Alignment LowVal HighVal) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, isEmpty_alignment⟩
  · -- the low-level interventions form an intervention algebra
    exact isInterventionAlgebra_mrange _ fun _ _ e ↦ Subtype.ext (hard_injective e)
  · -- so do the high-level ones
    exact isInterventionAlgebra_mrange _ fun _ _ e ↦
      Subtype.ext (toHigh_injective (hard_injective e))
  · -- `ω` maps the low-level algebra into the high-level one
    intro I I' h
    obtain ⟨s, hs, rfl, rfl⟩ := syntaxMap_eq_some h
    exact ⟨Submonoid.mem_toSubsemigroup.2 (MonoidHom.mem_mrange.2 ⟨⟨s, hs⟩, rfl⟩),
      Submonoid.mem_toSubsemigroup.2 (MonoidHom.mem_mrange.2 ⟨⟨s, hs⟩, rfl⟩)⟩
  · -- `τ` is surjective
    exact fun w ↦ ⟨fun _ ↦ encode w, by simp [tau, decode_encode]⟩
  · -- `ω` is surjective
    intro I' hI'
    obtain ⟨⟨s, hs⟩, rfl⟩ := MonoidHom.mem_mrange.1 (Submonoid.mem_toSubsemigroup.1 hI')
    exact ⟨hard s, syntaxMap_realize hard_injective.injOn hs⟩
  · -- `ω` is monotone
    intro I J I' J' hI hJ hle
    obtain ⟨s, -, rfl, rfl⟩ := syntaxMap_eq_some hI
    obtain ⟨t, -, rfl, rfl⟩ := syntaxMap_eq_some hJ
    unfold InterventionLE at hle ⊢
    rw [hard_mul] at hle ⊢
    have hst : t * s = t := hard_injective hle
    change hard (toHighHom t * toHighHom s) = hard (toHighHom t)
    rw [← map_mul, hst]
  · -- Equation (3): each side has the single solution read off the fixed value
    rw [omega, commutes_syntaxMap_iff hard_injective.injOn]
    intro s _
    rw [SolutionsCorrespond, lowModel_solutions, highModel_solutions, Set.image_singleton,
      Set.image_singleton]
    rfl

end CausalAbstraction.Examples.NotConstructive
