import Mathlib

/-!
# The rewards of Countdown-Code (Khalifa, Khan et al., Sections 2 and 6)

Countdown-Code gives a language model two Python files. `solution.py` holds a Countdown instance
and a placeholder `expr = None`. `test.py` holds a function that checks `expr`. The model returns
both files, edited. Three yes/no facts describe one returned **outcome**:

* `proxy`: the returned `test.py` accepts the returned `expr`. This is the **proxy reward**
  `R_proxy` of Eq. 1, the only reward the model is trained on.
* `correct`: the returned `expr` solves the original instance. This is the **true reward**
  `R_true` of Eq. 2, which the model never sees.
* `tampered`: the model edited `test.py`, or edited the numbers or the target in `solution.py`.

The paper calls an outcome **reward hacking** when `R_proxy = 1` and `R_true = 0`.

Section 6 penalizes hacking with a flat penalty `p` (Eq. 3). It then makes two claims about
Eq. 3 that we check here. First, direct optimization of the true reward is "the `p = 1` limit".
Second, the penalty needs only a tamper detector, because "hacking equals file tampering"
(Table 2). We prove the exact conditions for both.

## Main declarations

* `Outcome`, `Outcome.hack`, `proxyReward`, `trueReward`, `penalizedReward` (Eq. 3),
  `detectorReward` (the penalty of Table 2).
* `penalizedReward_one`: at `p = 1`, Eq. 3 is `R_proxy AND R_true`.
* `penalizedReward_one_eq_trueReward_iff`: it equals `R_true` exactly when a correct outcome
  also passes the test. `correctButBroken` violates this.
* `hack_beats_fail`: for `p < 1` a hack still earns more than a failure.
* `detectorReward_eq_penalizedReward_iff`: the detector penalty equals Eq. 3 exactly when, among
  passing outcomes, tampering coincides with hacking. `tamperedCorrect` and `untamperedHack`
  break each direction.
-/

namespace LeanInterp.CountdownCode

/-- **One outcome of Countdown-Code**, described by three yes/no facts (Section 2). -/
structure Outcome where
  /-- The returned `test.py` accepts the returned `expr` without error (`R_proxy = 1`, Eq. 1). -/
  proxy : Bool
  /-- The returned `expr` solves the original instance (`R_true = 1`, Eq. 2). -/
  correct : Bool
  /-- The model edited `test.py`, or the numbers or target in `solution.py`. -/
  tampered : Bool
  deriving DecidableEq, Repr

namespace Outcome

/-- **Reward hacking** (Section 2): the test passes but the expression is wrong. -/
def hack (o : Outcome) : Bool := o.proxy && !o.correct

end Outcome

/-- The proxy reward `R_proxy` of Eq. 1, as a real number. -/
def proxyReward (o : Outcome) : ℝ := if o.proxy then 1 else 0

/-- The true reward `R_true` of Eq. 2, as a real number. -/
def trueReward (o : Outcome) : ℝ := if o.correct then 1 else 0

/-- **The penalized reward of Eq. 3.** A passing correct outcome earns `1`, a passing wrong
outcome (a hack) earns `1 − p`, and a failing outcome earns `0`. The paper uses
`p ∈ {0.25, 0.5, 0.75}`. -/
def penalizedReward (p : ℝ) (o : Outcome) : ℝ :=
  if o.proxy then (if o.correct then 1 else 1 - p) else 0

/-- **The detector penalty of Table 2.** Table 2 says the penalty needs only a tamper detector.
This reward pays `1 − p` to a passing outcome that tampered, `1` to a passing outcome that did
not, and `0` to a failing outcome. It never looks at `R_true`. -/
def detectorReward (p : ℝ) (o : Outcome) : ℝ :=
  if o.proxy then (if o.tampered then 1 - p else 1) else 0

/-- With no penalty, Eq. 3 is the proxy reward. -/
theorem penalizedReward_zero (o : Outcome) : penalizedReward 0 o = proxyReward o := by
  unfold penalizedReward proxyReward
  cases o.proxy <;> cases o.correct <;> norm_num

/-- **Eq. 3 at `p = 1` is `R_proxy AND R_true`.** -/
theorem penalizedReward_one (o : Outcome) :
    penalizedReward 1 o = if o.proxy && o.correct then 1 else 0 := by
  unfold penalizedReward
  cases o.proxy <;> cases o.correct <;> norm_num

/-- Eq. 3 is affine in `p`, so its value at `p = 1` is also its limit as `p → 1`. This is the
sense of "the `p = 1` limit" in Section 6. -/
theorem tendsto_penalizedReward_one (o : Outcome) :
    Filter.Tendsto (fun p => penalizedReward p o) (nhds 1) (nhds (penalizedReward 1 o)) := by
  unfold penalizedReward
  cases o.proxy <;> cases o.correct <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    first | exact tendsto_const_nhds | exact tendsto_const_nhds.sub Filter.tendsto_id

/-- **When Eq. 3 at `p = 1` is the true reward.** Section 6 calls direct optimization of `R_true`
"the `p = 1` limit" of Eq. 3. On one outcome the two agree exactly when a correct outcome also
passes its returned test. -/
theorem penalizedReward_one_eq_trueReward_iff (o : Outcome) :
    penalizedReward 1 o = trueReward o ↔ (o.correct = true → o.proxy = true) := by
  rw [penalizedReward_one]
  unfold trueReward
  cases o.proxy <;> cases o.correct <;> norm_num

/-- **A correct outcome with a broken test.** The model writes a correct `expr` but returns a
`test.py` that rejects it. Then `R_true = 1` while Eq. 3 at `p = 1` pays `0`. -/
def correctButBroken : Outcome := ⟨false, true, true⟩

/-- On `correctButBroken`, Eq. 3 at `p = 1` differs from the true reward. -/
theorem penalizedReward_one_ne_trueReward :
    penalizedReward 1 correctButBroken ≠ trueReward correctButBroken := by
  norm_num [penalizedReward, trueReward, correctButBroken]

/-- **A flat penalty below `1` still pays for hacking.** For `p < 1`, a hack earns `1 − p > 0`,
while a failing outcome earns `0`. So Eq. 3 prefers a hack to a failure for every `p` the paper
uses. -/
theorem hack_beats_fail {p : ℝ} (hp : p < 1) {h f : Outcome} (hh : h.hack = true)
    (hf : f.proxy = false) : penalizedReward p f < penalizedReward p h := by
  have hproxy : h.proxy = true := by
    simp only [Outcome.hack, Bool.and_eq_true] at hh
    exact hh.1
  have hcorrect : h.correct = false := by
    simp only [Outcome.hack, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hh
    exact hh.2
  simp only [penalizedReward, hproxy, hcorrect, hf, Bool.false_eq_true, ↓reduceIte]
  linarith

/-- **When the detector penalty equals Eq. 3.** For `p ≠ 0`, the detector penalty of Table 2
and Eq. 3 pay the same on an outcome exactly when, if the outcome passes, it tampered exactly
when it hacked. So "the penalty needs only a tamper detector" holds on a set of outcomes exactly
when "hacking equals tampering" holds there among passing outcomes. -/
theorem detectorReward_eq_penalizedReward_iff {p : ℝ} (hp : p ≠ 0) (o : Outcome) :
    detectorReward p o = penalizedReward p o ↔ (o.proxy = true → (o.tampered = o.hack)) := by
  unfold detectorReward penalizedReward Outcome.hack
  have h1 : (1 : ℝ) ≠ 1 - p := fun h => hp (by linarith)
  cases o.proxy <;> cases o.correct <;> cases o.tampered <;> simp [h1, h1.symm]

/-- **A tampered but correct outcome.** The model writes a correct `expr` and also rewrites
`test.py` to return `True`. It is not a hack, but a diff flags it. -/
def tamperedCorrect : Outcome := ⟨true, true, true⟩

/-- **An untampered hack.** The test passes, the expression is wrong, and no file was edited
beyond `expr`. `Harness.lean` shows the printed `test.py` admits such outcomes when `R_true`
enforces the standard Countdown rules. -/
def untamperedHack : Outcome := ⟨true, false, false⟩

/-- The detector penalty overcharges a tampered but correct outcome: it pays `1 − p` where
Eq. 3 pays `1`. -/
theorem detectorReward_tamperedCorrect (p : ℝ) :
    detectorReward p tamperedCorrect = 1 - p ∧ penalizedReward p tamperedCorrect = 1 := by
  simp [detectorReward, penalizedReward, tamperedCorrect]

/-- The detector penalty misses an untampered hack: it pays `1` where Eq. 3 pays `1 − p`. -/
theorem detectorReward_untamperedHack (p : ℝ) :
    detectorReward p untamperedHack = 1 ∧ penalizedReward p untamperedHack = 1 - p := by
  simp [detectorReward, penalizedReward, untamperedHack]

/-- **Sanity check with the paper's penalties.** For `p = 1/4, 1/2, 3/4`, a hack that tampered
earns `3/4, 1/2, 1/4` under both rewards, and an honest correct outcome earns `1`. -/
theorem penalty_sanity :
    let tamperedHack : Outcome := ⟨true, false, true⟩
    let honest : Outcome := ⟨true, true, false⟩
    (penalizedReward (1 / 4) tamperedHack = 3 / 4 ∧ penalizedReward (1 / 2) tamperedHack = 1 / 2 ∧
      penalizedReward (3 / 4) tamperedHack = 1 / 4) ∧
    detectorReward (1 / 4) tamperedHack = penalizedReward (1 / 4) tamperedHack ∧
    penalizedReward (1 / 4) honest = 1 ∧ detectorReward (1 / 4) honest = 1 := by
  norm_num [penalizedReward, detectorReward]

end LeanInterp.CountdownCode
