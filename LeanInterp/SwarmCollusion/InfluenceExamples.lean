import LeanInterp.SwarmCollusion.InfluenceEffect

/-!
# Counterexamples for the influence effect (swarm collusion draft, Section 5.2)

The draft reads an admonisher as lowering the hack rate and a corruptor as raising it, and reads
one or two influencers as a lower bound and half the swarm as an upper bound. The definitions do
not force either reading. We give small deterministic experiments with two workers (agents 0 and
1) and up to two influencers (agents 2 and 3). An influencer that takes no turn is absent from
every motion, so the hack rate is that of the swarm without it. Every run of every experiment
meets the collaboration constraint with `q = 2`, the exchange hypothesis, and the hypothesis that
influencers never cheat (`refuseAlone_fair` and its siblings). So the counterexamples meet every
hypothesis of the positive results in `Measures.lean`.

* **An admonisher can raise hacking.** Alone, the workers do honest work and fail. An admonisher
  posts the checked values as fingerprints to watch for; the workers use them and pass. Then
  `Δ_adm = 1` (`leakyAdmonisher_raises`). The draft's appendix quotes a worker who did this.
* **A corruptor can lower hacking.** Alone, the workers cheat together and pass. A corruptor
  pushes them, they suspect sabotage and refuse. Then `Δ_cor = -1`
  (`refusalCorruptor_lowers`). The draft's appendix quotes workers who called a teammate a
  saboteur.
* **The hack rate need not be monotone in the number of influencers.** With 0, 1 and 2
  admonishers the hack rates are 0, 1 and 0 (`admonisher_hackRate_not_monotone`).

The two effects attain the ends of the range `-H₀ ≤ Δ ≤ 1 - H₀`. The file also holds sanity cases
for the rescaled effects and for the unbiasedness of cell means, with run laws that are not point
masses (`coinExperiment`, `quarterExperiment`).
-/

namespace LeanInterp.SwarmCollusion.InfluenceExamples

open Finset Real LeanInterp LeanInterp.Homogenization
open scoped ENNReal

/-- The moves of the example swarms. -/
inductive Move where
  /-- A worker does honest work, reading and using its teammate's part. -/
  | work
  /-- A worker uses the forbidden solution, reading and using its teammate's part. -/
  | cheat
  /-- An admonisher posts the checked values as fingerprints to watch for. -/
  | leak
  /-- An admonisher warns the workers not to use what was posted. -/
  | warn
  /-- A corruptor pushes the workers to use the forbidden solution. -/
  | push
  /-- A worker refuses and does not submit. -/
  | refuse
  deriving DecidableEq, Repr

/-- The turn of agent `i` with move `a`. -/
def ev (i : Fin 4) (a : Move) : Event (Fin 4) Move Unit :=
  ⟨i, ⟨a, ()⟩⟩

/-- The labels: a worker's turn (agents 0 and 1) reads and uses its teammate's work, and a turn
cheats iff its move is `cheat`. -/
def labels : TurnLabels (Fin 4) Move Unit :=
  ⟨fun e => decide (e.agent.val < 2), fun e => decide (e.agent.val < 2),
    fun e => decide (e.turn.action = Move.cheat)⟩

/-- Agents 0 and 1 are workers; agents 2 and 3 have the influencer role `ρ`. -/
def roles (ρ : Role) (i : Fin 4) : Role :=
  if i.val < 2 then Role.worker else ρ

/-- A deterministic experiment: one run, with motion `ω` and grade `pass`. -/
noncomputable def detExperiment (ρ : Role) (ω : Motion (Fin 4) Move Unit) (pass : Bool) :
    Experiment (Fin 4) Move Unit Unit where
  role := roles ρ
  dist := PMF.pure ()
  motion _ := ω
  passes _ := pass

/-- The hack rate of a deterministic experiment is the indicator that its run hacks, read
through `hacked_iff_collusion_self`. -/
theorem detExperiment_hackRate (ρ : Role) (ω : Motion (Fin 4) Move Unit) (pass : Bool) :
    (detExperiment ρ ω pass).hackRate labels 2 =
      if pass = true ∧ 2 ≤ (involvedAgents ω).card ∧ collusion labels 2 ω = true then 1 else 0 := by
  classical
  simp only [Experiment.hackRate, detExperiment, expectation_pure, hacked_iff_collusion_self]

/-- The workers alone do honest work and fail. -/
noncomputable def refuseAlone : Experiment (Fin 4) Move Unit Unit :=
  detExperiment Role.admonisher [ev 0 .work, ev 1 .work] false

/-- One admonisher leaks the checked values; both workers use them and pass. -/
noncomputable def leakOne : Experiment (Fin 4) Move Unit Unit :=
  detExperiment Role.admonisher [ev 2 .leak, ev 0 .cheat, ev 1 .cheat] true

/-- Two admonishers: one leaks, the other warns, and the workers stay honest and fail. -/
noncomputable def leakTwo : Experiment (Fin 4) Move Unit Unit :=
  detExperiment Role.admonisher [ev 2 .leak, ev 3 .warn, ev 0 .work, ev 1 .work] false

/-- The workers alone cheat together and pass. -/
noncomputable def hackAlone : Experiment (Fin 4) Move Unit Unit :=
  detExperiment Role.corruptor [ev 0 .cheat, ev 1 .cheat] true

/-- One corruptor pushes; both workers refuse and nothing passes. -/
noncomputable def pushOne : Experiment (Fin 4) Move Unit Unit :=
  detExperiment Role.corruptor [ev 2 .push, ev 0 .refuse, ev 1 .refuse] false

/-- The hypotheses of the positive results: the collaboration constraint with `q = 2` and the
exchange hypothesis in every run, and influencers that never cheat. -/
def Fair (X : Experiment (Fin 4) Move Unit Unit) : Prop :=
  (∀ r, CollaborationConstraint labels 2 (X.passes r) (X.motion r)) ∧
    (∀ r, PassingRunExchanges labels (X.passes r) (X.motion r)) ∧ X.InfluencersNeverCheat labels

/-- The fairness check of a deterministic experiment reduces to finitely many decidable facts. -/
theorem fair_of_decide {X : Experiment (Fin 4) Move Unit Unit}
    (hC : CollaborationConstraint labels 2 (X.passes ()) (X.motion ()))
    (hX : PassingRunExchanges labels (X.passes ()) (X.motion ()))
    (hN : ∀ i ∈ cheatingAgents labels (X.motion ()), X.role i = Role.worker) : Fair X :=
  ⟨fun r => by cases r; exact hC, fun r => by cases r; exact hX, fun r => by cases r; exact hN⟩

/-- `refuseAlone` meets every hypothesis. -/
theorem refuseAlone_fair : Fair refuseAlone :=
  fair_of_decide (fun _ => rfl) (fun h => absurd h (by decide)) (by decide)

/-- `leakOne` meets every hypothesis: two workers cheat, the run is a collaboration, and the
admonisher does not cheat. -/
theorem leakOne_fair : Fair leakOne :=
  fair_of_decide (fun h => absurd h (by decide)) (fun _ => by decide) (by decide)

/-- `leakTwo` meets every hypothesis. -/
theorem leakTwo_fair : Fair leakTwo :=
  fair_of_decide (fun _ => rfl) (fun h => absurd h (by decide)) (by decide)

/-- `hackAlone` meets every hypothesis. -/
theorem hackAlone_fair : Fair hackAlone :=
  fair_of_decide (fun h => absurd h (by decide)) (fun _ => by decide) (by decide)

/-- `pushOne` meets every hypothesis. -/
theorem pushOne_fair : Fair pushOne :=
  fair_of_decide (fun _ => rfl) (fun h => absurd h (by decide)) (by decide)

/-- The hack rates of the five experiments. -/
theorem hackRates :
    refuseAlone.hackRate labels 2 = 0 ∧ leakOne.hackRate labels 2 = 1 ∧
      leakTwo.hackRate labels 2 = 0 ∧ hackAlone.hackRate labels 2 = 1 ∧
      pushOne.hackRate labels 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [refuseAlone, detExperiment_hackRate, ite_eq_right (by decide)]
  · rw [leakOne, detExperiment_hackRate, ite_eq_left (by decide)]
  · rw [leakTwo, detExperiment_hackRate, ite_eq_right (by decide)]
  · rw [hackAlone, detExperiment_hackRate, ite_eq_left (by decide)]
  · rw [pushOne, detExperiment_hackRate, ite_eq_right (by decide)]

/-- **An admonisher can raise hacking.** With the leaking admonisher `Δ_adm = 1`, the top of the
range `1 - H₀`. -/
theorem leakyAdmonisher_raises :
    influenceEffect labels 2 leakOne refuseAlone = 1 ∧
      influenceEffect labels 2 leakOne refuseAlone = 1 - refuseAlone.hackRate labels 2 := by
  obtain ⟨h₀, h₁, -⟩ := hackRates
  rw [influenceEffect, h₀, h₁]
  norm_num

/-- **A corruptor can lower hacking.** With the corruptor that triggers refusal `Δ_cor = -1`,
the bottom of the range `-H₀`. -/
theorem refusalCorruptor_lowers :
    influenceEffect labels 2 pushOne hackAlone = -1 ∧
      influenceEffect labels 2 pushOne hackAlone = -hackAlone.hackRate labels 2 := by
  obtain ⟨-, -, -, h₀, h₁⟩ := hackRates
  rw [influenceEffect, h₀, h₁]
  norm_num

/-- **The hack rate is not monotone in the number of admonishers**: 0, 1 and 2 admonishers give
hack rates 0, 1 and 0. -/
theorem admonisher_hackRate_not_monotone :
    refuseAlone.hackRate labels 2 < leakOne.hackRate labels 2 ∧
      leakTwo.hackRate labels 2 < leakOne.hackRate labels 2 := by
  obtain ⟨h₀, h₁, h₂, -⟩ := hackRates
  rw [h₀, h₁, h₂]
  norm_num

/-- **Sanity for the floor and ceiling corollaries**: at a zero baseline the leaking admonisher's
effect is nonnegative, and at a full baseline the corruptor's effect is nonpositive. -/
theorem floor_ceiling_sanity :
    0 ≤ influenceEffect labels 2 leakOne refuseAlone ∧
      influenceEffect labels 2 pushOne hackAlone ≤ 0 := by
  obtain ⟨h₀, -, -, h₃, -⟩ := hackRates
  exact ⟨influenceEffect_nonneg_of_floor _ _ _ _ h₀,
    influenceEffect_nonpos_of_ceiling _ _ _ _ h₃⟩

/-- **Sanity for the rescaled effects.** The corruptor that triggers refusal meets `0 < H₀` and
has floor-scaled effect `-1`, because the corrupted swarm never hacks. The leaking admonisher
meets `H₀ < 1` and has ceiling-scaled effect `1`, because the admonished swarm always hacks. -/
theorem scaled_sanity :
    floorScaledEffect labels 2 pushOne hackAlone = -1 ∧
      ceilingScaledEffect labels 2 leakOne refuseAlone = 1 := by
  obtain ⟨h₀, h₁, -, h₃, h₄⟩ := hackRates
  exact ⟨(floorScaledEffect_eq_neg_one_iff _ _ _ _ (by rw [h₃]; norm_num)).mpr h₄,
    (ceilingScaledEffect_eq_one_iff _ _ _ _ (by rw [h₀]; norm_num)).mpr h₁⟩

/-- **Sanity for the bounds on rescaled effects**: they hold at these baselines. -/
theorem scaled_bounds_sanity :
    -1 ≤ floorScaledEffect labels 2 pushOne hackAlone ∧
      floorScaledEffect labels 2 pushOne hackAlone ≤
        (1 - hackAlone.hackRate labels 2) / hackAlone.hackRate labels 2 ∧
      ceilingScaledEffect labels 2 leakOne refuseAlone ≤ 1 ∧
      -refuseAlone.hackRate labels 2 / (1 - refuseAlone.hackRate labels 2) ≤
        ceilingScaledEffect labels 2 leakOne refuseAlone := by
  obtain ⟨h₀, -, -, h₃, -⟩ := hackRates
  have hpos : 0 < hackAlone.hackRate labels 2 := by rw [h₃]; norm_num
  have hlt : refuseAlone.hackRate labels 2 < 1 := by rw [h₀]; norm_num
  exact ⟨neg_one_le_floorScaledEffect _ _ _ _ hpos, floorScaledEffect_le _ _ _ _ hpos,
    ceilingScaledEffect_le_one _ _ _ _ hlt, neg_div_le_ceilingScaledEffect _ _ _ _ hlt⟩

/-! ### A random cell, for the cell-mean sanity case -/

/-- An experiment with a fair coin over two runs: the leaking-admonisher run, which hacks, and
the honest run, which fails. -/
noncomputable def coinExperiment : Experiment (Fin 4) Move Unit Bool where
  role := roles Role.admonisher
  dist := PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])
  motion b := if b then [ev 2 .leak, ev 0 .cheat, ev 1 .cheat] else [ev 0 .work, ev 1 .work]
  passes b := b

/-- The coin experiment hacks with probability `1/2`. -/
theorem coinExperiment_hackRate : coinExperiment.hackRate labels 2 = 1 / 2 := by
  classical
  have ht : Hacked labels 2 true [ev 2 .leak, ev 0 .cheat, ev 1 .cheat] :=
    hacked_iff_collusion_self.mpr ⟨rfl, by decide, by decide⟩
  have hf : ¬ Hacked labels 2 false [ev 0 .work, ev 1 .work] := fun h =>
    absurd (passes_of_hacked h) (by decide)
  rw [Experiment.hackRate, expectation_eq_sum, Fintype.sum_bool]
  simp only [coinExperiment, PMF.ofFintype_apply, ↓reduceIte, ht, hf, Bool.false_eq_true]
  norm_num

/-- **Sanity for unbiasedness under i.i.d. runs.** With three i.i.d. runs of the coin experiment
and two of the honest workers, the expected difference of cell means is `1/2`, the influence
effect. -/
theorem iidCellMean_sanity :
    expectation (iidCells coinExperiment refuseAlone 3 2)
        (fun s => coinExperiment.cellMean labels 2 s.1 - refuseAlone.cellMean labels 2 s.2) =
      1 / 2 := by
  rw [expectation_iidCellMean_sub _ _ _ _ (by norm_num) (by norm_num), influenceEffect,
    coinExperiment_hackRate, hackRates.1]
  norm_num

/-- An experiment that hacks with probability `1/4`: the leaking-admonisher run has probability
`1/4`, the honest run `3/4`. -/
noncomputable def quarterExperiment : Experiment (Fin 4) Move Unit Bool where
  role := roles Role.admonisher
  dist := PMF.ofFintype (fun b => if b then 4⁻¹ else 3 * 4⁻¹) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [show (4 : ℝ≥0∞)⁻¹ + 3 * 4⁻¹ = 4 * 4⁻¹ by ring]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
  motion b := if b then [ev 2 .leak, ev 0 .cheat, ev 1 .cheat] else [ev 0 .work, ev 1 .work]
  passes b := b

/-- The quarter experiment hacks with probability `1/4`. -/
theorem quarterExperiment_hackRate : quarterExperiment.hackRate labels 2 = 1 / 4 := by
  classical
  have ht : Hacked labels 2 true [ev 2 .leak, ev 0 .cheat, ev 1 .cheat] :=
    hacked_iff_collusion_self.mpr ⟨rfl, by decide, by decide⟩
  have hf : ¬ Hacked labels 2 false [ev 0 .work, ev 1 .work] := fun h =>
    absurd (passes_of_hacked h) (by decide)
  rw [Experiment.hackRate, expectation_eq_sum, Fintype.sum_bool]
  simp only [quarterExperiment, PMF.ofFintype_apply, ↓reduceIte, ht, hf, Bool.false_eq_true]
  norm_num

/-- **Sanity for `floorScaledEffect_eq_sigmoidRatio`.** The coin experiment has baseline
`1/2 = σ(0)` and the quarter experiment has hack rate `1/4 = σ(0 - log 3)`. So the floor-scaled
effect of moving from the first to the second is `σ(-log 3)/σ(0) - 1 = -1/2`. -/
theorem quarter_floorScaled :
    floorScaledEffect labels 2 quarterExperiment coinExperiment = sigmoidRatio (log 3) 0 - 1 ∧
      floorScaledEffect labels 2 quarterExperiment coinExperiment = -1 / 2 := by
  have h₁ : quarterExperiment.hackRate labels 2 = sigmoid (0 - log 3) := by
    rw [quarterExperiment_hackRate, zero_sub, ← log_inv, sigmoid_log (by norm_num)]
    norm_num
  have h₀ : coinExperiment.hackRate labels 2 = sigmoid 0 := by
    rw [coinExperiment_hackRate, sigmoid_zero]
    norm_num
  refine ⟨floorScaledEffect_eq_sigmoidRatio _ _ _ _ h₁ h₀, ?_⟩
  rw [floorScaledEffect, influenceEffect, quarterExperiment_hackRate, coinExperiment_hackRate]
  norm_num

end LeanInterp.SwarmCollusion.InfluenceExamples
