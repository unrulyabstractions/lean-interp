import Mathlib
import LeanInterp.CategoricalCybernetics.Optic
import LeanInterp.CategoricalCybernetics.ParaLens

/-!
# The improviser as a lens: playing forward, telling backward

This file formalizes result M5 of the improvisation design, and the learning rule of M16(b).

Pressing (1987) models an improviser who generates the next event cluster from its state, then
folds what actually sounded back into the state. We read one beat as a lens
`(get, put) : (X, X) ⇄ (Y, Y)` closed by a world `w : Y → Y` (`Lens.costate`): the agent plays
`get x`, the world answers `w (get x)`, and the agent integrates the answer by `put`.

The classical **lens laws** are PutGet, GetPut and PutPut. They describe a lens that reads and
writes one field of the state exactly. We prove three things.

* **Collapse.** If the played lens obeys PutGet, the played sequence is the world's own orbit of
  the first cluster. The state never enters it. So the lens laws cannot hold for the generator.
* **Separation.** The improviser is a triple: a generator `play`, an integration `integrate`, and
  a description `describe`. The description lens `(describe, integrate)` may obey PutGet: after
  each beat the self tells the cluster that sounded as the one it now holds. Pressing's
  integration is "virtually complete", not exact (p. 21), so this is an idealization.
* **Constant complement.** A lens obeys all three laws exactly when the state splits as
  `Y × C` with `C` untouched (Bancilhon and Spyratos 1981; Foster et al. 2007). Then all fibres
  of `get` have the same size. A lens that counts surprises obeys PutGet and GetPut but not
  PutPut.

**Where the reading stops.** No source uses lenses. A constant complement is our image of a core
fixed before every context, the target of Saketopoulou and Pellegrini's critique. The surprise
counter marks surprises; it does not rewrite the meaning of the past.

## Main declarations

* `Improvisation.PutGet`, `Improvisation.GetPut`, `Improvisation.PutPut`,
  `Improvisation.VeryWellBehaved`.
* `Improvisation.get_iterate_costate_of_putGet`: the collapse (M5a).
* `Improvisation.Improviser`, `Improvisation.Improviser.describe_beat`: the separation (M5b).
* `Improvisation.ofComplement`, `Improvisation.veryWellBehaved_ofComplement`,
  `Improvisation.complementEquiv`, `Improvisation.card_eq_mul_of_veryWellBehaved`: M5c.
* `Improvisation.surpriseLens`, `Improvisation.surpriseLens_laws`: M5d.
* `Improvisation.gradientDescent_put_rescorlaWagner`: M16(b).
-/

universe u

namespace LeanInterp.Improvisation

open CategoricalCybernetics

variable {X Y : Type u}

/-! ## The lens laws -/

/-- **PutGet**: after writing `y`, reading gives back `y`. -/
def PutGet (ℓ : Lens X X Y Y) : Prop := ∀ x y, ℓ.get (ℓ.put x y) = y

/-- **GetPut**: writing back what was read changes nothing. -/
def GetPut (ℓ : Lens X X Y Y) : Prop := ∀ x, ℓ.put x (ℓ.get x) = x

/-- **PutPut**: a second write erases every trace of the first. -/
def PutPut (ℓ : Lens X X Y Y) : Prop := ∀ x y y', ℓ.put (ℓ.put x y) y' = ℓ.put x y'

/-- A lens is **very well behaved** when it obeys all three laws. -/
def VeryWellBehaved (ℓ : Lens X X Y Y) : Prop := PutGet ℓ ∧ GetPut ℓ ∧ PutPut ℓ

/-! ## Collapse: PutGet on the played lens erases the self -/

/-- One beat under PutGet: the next played cluster is the world's answer to the last one. -/
theorem get_costate_of_putGet {ℓ : Lens X X Y Y} (h : PutGet ℓ) (w : Y → Y) (x : X) :
    ℓ.get (ℓ.costate w x) = w (ℓ.get x) :=
  h x _

/-- **Collapse** (M5a). If the played lens obeys PutGet, then after `t` beats the played cluster
is `w^t` applied to the first cluster. The played sequence is the world's orbit; the state never
enters it. -/
theorem get_iterate_costate_of_putGet {ℓ : Lens X X Y Y} (h : PutGet ℓ) (w : Y → Y)
    (t : ℕ) (x : X) : ℓ.get ((ℓ.costate w)^[t] x) = w^[t] (ℓ.get x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih, get_costate_of_putGet h, ← Function.iterate_succ_apply,
      Function.iterate_succ_apply']

/-! ## The improviser: generator, integration, description -/

/-- **An improviser** (M5b, after Pressing 1987, pp. 20 to 23). It plays a cluster from its state,
integrates the cluster that actually sounded, and describes afterward what it holds. -/
structure Improviser (X Y : Type u) where
  /-- The generator `g`: the intended next cluster. -/
  play : X → Y
  /-- The integration `put`: fold the cluster that sounded into the state. -/
  integrate : X → Y → X
  /-- The description `d`: the self's account of the cluster it holds. -/
  describe : X → Y

namespace Improviser

/-- The played lens `(play, integrate)`. -/
def playedLens (A : Improviser X Y) : Lens X X Y Y := ⟨A.play, A.integrate⟩

/-- The description lens `(describe, integrate)`. -/
def descriptionLens (A : Improviser X Y) : Lens X X Y Y := ⟨A.describe, A.integrate⟩

/-- **One beat** with world `w`: play, hear the world's answer, integrate it. -/
def beat (A : Improviser X Y) (w : Y → Y) : X → X := A.playedLens.costate w

/-- **Retrospective inevitability** (M5b). Immediate unpacking of `PutGet` for the description lens:
if `descriptionLens` obeys `PutGet`, then after each beat the self describes the cluster that
sounded (the world's answer to what it played), while the generator itself obeys no law. -/
theorem describe_beat (A : Improviser X Y) (h : PutGet A.descriptionLens) (w : Y → Y) (x : X) :
    A.describe (A.beat w x) = w (A.play x) :=
  h x _

end Improviser

/-- **Sanity check for M5.** The contrast improviser on `Bool` always plays the opposite of the
cluster it holds and integrates by holding what sounded. With an echoing world, its description
lens obeys PutGet, its played lens does not, and its played sequence alternates. The world's
orbit of the first cluster is constant, so the collapse does not happen. -/
theorem contrast_improviser :
    let A : Improviser Bool Bool := ⟨not, fun _ y ↦ y, id⟩
    PutGet A.descriptionLens ∧ ¬ PutGet A.playedLens ∧
      A.play (A.beat id false) ≠ (id : Bool → Bool) (A.play false) := by
  refine ⟨fun _ _ ↦ rfl, fun h ↦ absurd (h false false) (by decide), by decide⟩

/-! ## Constant complements -/

/-- **The lens of a constant complement** (M5c): the state splits as `Y × C`. The lens reads the
`Y` part and writes it, leaving the complement `C` untouched. -/
def ofComplement {C : Type u} (e : X ≃ Y × C) : Lens X X Y Y :=
  ⟨fun x ↦ (e x).1, fun x y ↦ e.symm (y, (e x).2)⟩

/-- A constant-complement lens obeys all three lens laws. -/
theorem veryWellBehaved_ofComplement {C : Type u} (e : X ≃ Y × C) :
    VeryWellBehaved (ofComplement e) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_, fun x y y' ↦ ?_⟩ <;>
    simp only [ofComplement, Equiv.apply_symm_apply, Prod.mk.eta, Equiv.symm_apply_apply]

/-- **Every very well-behaved lens has a constant complement** (M5c). Fix a cluster `y₀`. The
complement is the fibre over `y₀`. A state `x` goes to its cluster and to `put x y₀`; a pair
`(y, c)` goes back to `put c y`. -/
def complementEquiv {ℓ : Lens X X Y Y} (h : VeryWellBehaved ℓ) (y₀ : Y) :
    X ≃ Y × {x // ℓ.get x = y₀} where
  toFun x := (ℓ.get x, ⟨ℓ.put x y₀, h.1 x y₀⟩)
  invFun p := ℓ.put p.snd.val p.fst
  left_inv x := by
    simp only
    rw [h.2.2, h.2.1]
  right_inv p := by
    obtain ⟨y, c, hc⟩ := p
    have hback : ℓ.put c y₀ = c := by rw [← hc, h.2.1]
    refine Prod.ext (h.1 c y) (Subtype.ext ?_)
    change ℓ.put (ℓ.put c y) y₀ = c
    rw [h.2.2, hback]

/-- **The fibres of a very well-behaved lens all have the same size** (M5c): the state count is
the cluster count times the size of one fibre. So the number of clusters divides the number of
states. -/
theorem card_eq_mul_of_veryWellBehaved {ℓ : Lens X X Y Y} (h : VeryWellBehaved ℓ) (y₀ : Y) :
    Nat.card X = Nat.card Y * Nat.card {x // ℓ.get x = y₀} := by
  rw [Nat.card_congr (complementEquiv h y₀), Nat.card_prod]

/-! ## The surprise counter -/

/-- **The surprise-marking lens** (M5d) on `Y × ZMod m`: it holds a cluster and a counter. Writing
a cluster different from the one held adds one to the counter. -/
def surpriseLens (Y : Type u) [DecidableEq Y] (m : ℕ) : Lens (Y × ULift.{u} (ZMod m))
    (Y × ULift.{u} (ZMod m)) Y Y :=
  ⟨Prod.fst, fun x y ↦ (y, ⟨x.2.down + if y = x.1 then 0 else 1⟩)⟩

/-- The surprise lens obeys PutGet and GetPut for every alphabet and modulus. -/
theorem surpriseLens_putGet_getPut (Y : Type u) [DecidableEq Y] (m : ℕ) :
    PutGet (surpriseLens Y m) ∧ GetPut (surpriseLens Y m) := by
  refine ⟨fun _ _ ↦ rfl, fun x ↦ ?_⟩
  simp only [surpriseLens, ite_true, add_zero]

/-- **The surprise lens breaks PutPut** (M5d). On three clusters with a counter modulo `4`,
moving away and back adds two surprises, while writing the original cluster directly adds none.
So it obeys PutGet and GetPut but has no constant complement. -/
theorem surpriseLens_laws :
    PutGet (surpriseLens (ULift (Fin 3)) 4) ∧ GetPut (surpriseLens (ULift (Fin 3)) 4) ∧
      ¬ PutPut (surpriseLens (ULift (Fin 3)) 4) := by
  refine ⟨(surpriseLens_putGet_getPut _ 4).1, (surpriseLens_putGet_getPut _ 4).2, fun h ↦ ?_⟩
  have h2 := congrArg (fun x ↦ x.2.down) (h (⟨0⟩, ⟨0⟩) ⟨1⟩ ⟨0⟩)
  revert h2
  decide

/-! ## Learning as gradient descent -/

/-- **The regularized squared-error loss** `½ (s - a)² + λ c s` whose gradient produces the
Rescorla-Wagner update (M16(b)). -/
noncomputable def rescorlaWagnerLoss (a lam c s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (s - a) ^ 2 + lam * c * s

/-- **Derivative of `rescorlaWagnerLoss`**: `d/ds [½ (s - a)² + λ c s] = s - a + λ c`. -/
theorem hasDerivAt_rescorlaWagnerLoss (a lam c s : ℝ) :
    HasDerivAt (rescorlaWagnerLoss a lam c) (s - a + lam * c) s := by
  have h1 : HasDerivAt (fun x : ℝ => x - a) 1 s := (hasDerivAt_id s).sub_const a
  have h2 : HasDerivAt (fun x : ℝ => (x - a) ^ 2) (2 * (s - a) ^ (2 - 1) * 1) s := h1.pow 2
  have h3 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * (x - a) ^ 2)
      ((1 / 2 : ℝ) * (2 * (s - a) ^ (2 - 1) * 1)) s := h2.const_mul (1 / 2 : ℝ)
  have h4 : HasDerivAt (fun x : ℝ => lam * c * x) (lam * c * 1) s :=
    (hasDerivAt_id s).const_mul (lam * c)
  have hsum : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * (x - a) ^ 2 + lam * c * x)
      ((1 / 2 : ℝ) * (2 * (s - a) ^ (2 - 1) * 1) + lam * c * 1) s := h3.add h4
  have hval : (1 / 2 : ℝ) * (2 * (s - a) ^ (2 - 1) * 1) + lam * c * 1 = s - a + lam * c := by
    ring
  rw [hval] at hsum
  exact hsum

/-- `deriv` form of `hasDerivAt_rescorlaWagnerLoss`. -/
theorem deriv_rescorlaWagnerLoss (a lam c s : ℝ) :
    deriv (rescorlaWagnerLoss a lam c) s = s - a + lam * c :=
  (hasDerivAt_rescorlaWagnerLoss a lam c s).deriv

/-- **The Rescorla-Wagner update is a gradient step** (M16(b)). Gradient descent with step `η` on
`rescorlaWagnerLoss a lam c` (`½ (s - a)² + λ c s`) has gradient `s - a + λ c`, and its update is
`s ← (1 - η) s + η a - η λ c`. This is the least-mean-squares rule (Sutton and Barto 1981). We use
it as one instance of Pressing's monotone strength update (p. 28). So the slow loop of the
improviser is `ParaLens.learner`. -/
theorem gradientDescent_put_rescorlaWagner (η s a lam c : ℝ) :
    (gradientDescent η).put s (s - a + lam * c) = (1 - η) * s + η * a - η * lam * c := by
  simp only [gradientDescent, smul_eq_mul]
  ring

/-- Gradient-descent step written directly with `deriv (rescorlaWagnerLoss a lam c) s`. -/
theorem gradientDescent_put_deriv_rescorlaWagner (η s a lam c : ℝ) :
    (gradientDescent η).put s (deriv (rescorlaWagnerLoss a lam c) s) =
      (1 - η) * s + η * a - η * lam * c := by
  rw [deriv_rescorlaWagnerLoss]
  exact gradientDescent_put_rescorlaWagner η s a lam c

end LeanInterp.Improvisation
