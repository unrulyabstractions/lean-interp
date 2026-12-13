import LeanInterp.BehaviorCategory.Basic
import LeanInterp.Improvisation.Translation

/-!
# Bridge: re-encodings of behaviors are translations that explain

The behavior category (`BehaviorCategory`) has characterizations of responses as objects and
affine re-encodings as morphisms. The improvisation design reads a narrative code as a
translation and says that a code **explains** a behavior when the behavior factors through it
(`Improvisation.Explains`, result M1).

We prove two links.

* **A re-encoding explains its target** (`reEncoding_explains`). If there is a morphism from
  characterization `B` to `B'`, then `B` explains `B'`: two responses that `B` scores alike are
  scored alike by `B'`. So a morphism can only coarsen what a characterization distinguishes, and
  the remainder of `B'` contains the remainder of `B` (`reEncoding_remainder_subset`).
* **Pulling back along a map translates along it** (`explains_pullbackChar`). The pulled-back
  characterization `pullbackChar τ B` is explained by `τ` itself. Its remainder contains the
  remainder of `τ`.

`reEncoding_explains_sanity` is a non-degenerate case: a constant re-encoding of a nonconstant
characterization.
-/

namespace LeanInterp.Bridges

open CategoryTheory LeanInterp.BehaviorCategory LeanInterp.Improvisation

variable {Y : Type*}

/-- **A re-encoding explains its target** (M1 in the behavior category). A morphism `B ⟶ B'`
sends each score of `B` to the score of `B'`, so equal scores under `B` stay equal under `B'`. -/
theorem reEncoding_explains {B B' : CharCat Y} (f : B ⟶ B') :
    Explains B.char.score B'.char.score := by
  intro y y' h
  change B'.char.score y = B'.char.score y'
  rw [← f.map_score y, ← f.map_score y', show B.char.score y = B.char.score y' from h]

/-- **A re-encoding can only enlarge the remainder.** What `B` cannot tell apart, `B'` cannot tell
apart either. -/
theorem reEncoding_remainder_subset {B B' : CharCat Y} (f : B ⟶ B') (A : Set Y) :
    remainder B.char.score A ⊆ remainder B'.char.score A :=
  remainder_mono_of_refines (reEncoding_explains f) A

/-- **Pulling back translates** (M1). The characterization pulled back along `τ` is explained by
`τ`: low-level outcomes with the same image get the same score. -/
theorem explains_pullbackChar {L H : Type*} (τ : L → H) {n : ℕ}
    (B : LeanInterp.Homogenization.BehaviorCharacterization H n) :
    Explains τ (pullbackChar τ B).score := by
  intro l l' h
  change B.score (τ l) = B.score (τ l')
  rw [show τ l = τ l' from h]

/-- **Sanity check.** On two responses, the characterization that scores the first `0` and the
second `1` re-encodes to the constant characterization `1/2` by a constant affine map. The source
is nonconstant, so the morphism genuinely merges, and `reEncoding_explains` applies. -/
theorem reEncoding_explains_sanity :
    ∃ (B B' : CharCat Bool) (_ : B ⟶ B'), B.char.score true ≠ B.char.score false ∧
      Explains B.char.score B'.char.score := by
  let B : CharCat Bool := @CharCat.mk Bool 1 ⟨fun b _ ↦ if b then 1 else 0, fun b _ ↦ by
    split_ifs <;> norm_num⟩
  let B' : CharCat Bool := @CharCat.mk Bool 1 ⟨fun _ _ ↦ (1 : ℝ) / 2, fun _ _ ↦ by norm_num⟩
  let f : B ⟶ B' := ⟨AffineMap.const ℝ (Fin 1 → ℝ) (fun _ ↦ (1 : ℝ) / 2), fun _ ↦ rfl⟩
  refine ⟨B, B', f, fun h ↦ ?_, reEncoding_explains f⟩
  have h0 := congrFun h 0
  simp only [B, ite_true, Bool.false_eq_true, ite_false] at h0
  exact one_ne_zero h0

end LeanInterp.Bridges
