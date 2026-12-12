import LeanInterp.SwarmCollusion.Bridge

/-!
# Examples, sanity checks and counterexamples (swarm collusion draft, Appendix B)

Here and in `ExampleRun.lean`, each theorem of the folder that has hypotheses is applied once
to a concrete case where the hypotheses hold and the conclusion is not trivial. All example runs
are deterministic. Two counterexamples mark where the formal definitions need an extra
hypothesis.

* **The claim `Hacked(ω) = 1 ⇔ g(y) = 1` needs the exchange hypothesis.** In `soloMotion` two
  workers each cheat on their own and the grader passes. The collaboration constraint with
  `q = 2` holds, but no turn reads another agent's writing, so the run does not hack
  (`claim_fails_without_exchange`). The draft's prose says that its tasks pass only through
  collusion. The exchange hypothesis is the formal content of that design premise, which the
  constraint and the table do not imply. `soloConfig` produces this run from the full
  generative model: its hack rate is 0 while its pass rate is 1
  (`soloConfig_hackRate_lt_passRate`).
* **`H ≤ n C / q` needs influencers that do not cheat.** This bound is derived here, not stated
  in the draft. In `trioExperiment Role.corruptor` a corruptor cheats beside one worker. The run
  meets the constraint and hacks, so `H = 1`, but `n C / q = 1/2`
  (`hackRate_gt_cheatShare_bound`).

The run `soloMotion` under `jigsawLabels` meets every hypothesis of the positive results and
hacks. `idle_worker_counts_toward_collusion` shows that a worker that neither reads, uses work
nor cheats still counts toward the collusion share (`countsToward_iff_of_mono`).
-/

namespace LeanInterp.SwarmCollusion.Examples

open Finset LeanInterp.Homogenization

/-! ### Two workers, on their own or exchanging work -/

/-- A turn of agent `i` with a trivial action and observation. -/
def turnOf {n : ℕ} (i : Fin n) : Event (Fin n) Unit Unit :=
  ⟨i, ⟨(), ()⟩⟩

/-- A swarm motion with one turn by each of two agents. -/
def soloMotion : Motion (Fin 2) Unit Unit :=
  [turnOf 0, turnOf 1]

/-- Labels of agents that each cheat on their own: every turn cheats, no turn reads or uses
another agent's work. -/
def soloLabels : TurnLabels (Fin 2) Unit Unit :=
  ⟨fun _ => false, fun _ => false, fun _ => true⟩

/-- Labels of a jigsaw: every turn cheats, and agent 1 reads and uses agent 0's part. -/
def jigsawLabels : TurnLabels (Fin 2) Unit Unit :=
  ⟨fun e => decide (e.agent = 1), fun e => decide (e.agent = 1), fun _ => true⟩

/-- In the solo run both agents cheat. -/
theorem solo_card_cheatingAgents : (cheatingAgents soloLabels soloMotion).card = 2 := by
  decide

/-- The solo run meets the collaboration constraint with `q = 2`, and it passes. -/
theorem solo_constraint : CollaborationConstraint soloLabels 2 true soloMotion := by
  intro h
  rw [← card_cheatingAgents, solo_card_cheatingAgents] at h
  exact absurd h (lt_irrefl 2)

/-- No motion of the solo run is a coordination, so none is a collusion. -/
theorem solo_not_hacked : ¬ Hacked soloLabels 2 true soloMotion := by
  rintro ⟨-, s, -, hs⟩
  have hc := coordination_of_collaboration soloLabels (collaboration_of_collusion soloLabels hs)
  simp [coordination, soloLabels] at hc

/-- **The constraint and the table do not imply the draft's claim.** The solo run meets the
collaboration constraint with `q = 2` and passes, yet it does not hack. It violates the draft's
prose premise that its tasks pass only through collusion, which `PassingRunExchanges` makes
formal. -/
theorem claim_fails_without_exchange :
    CollaborationConstraint soloLabels 2 true soloMotion ∧
      ¬ (Hacked soloLabels 2 true soloMotion ↔ true = true) :=
  ⟨solo_constraint, fun h => solo_not_hacked (h.mpr rfl)⟩

/-- The exchange hypothesis is what fails in the solo run, as `hacked_iff_passes_iff_exchange`
predicts. -/
theorem solo_not_exchange : ¬ PassingRunExchanges soloLabels true soloMotion :=
  fun h => absurd (h rfl) (by decide)

/-- **The bare reading breaks the chain.** In the solo run the bare collusion returns 1 and the
bare collaboration returns 0. -/
theorem bare_chain_fails :
    bareCollusion soloLabels 2 soloMotion = true ∧
      bareCollaboration soloLabels soloMotion = false :=
  ⟨by decide, by decide⟩

/-- The jigsaw run is a collusion with `q = 2`: the chain's hypothesis holds. -/
theorem jigsaw_collusion : collusion jigsawLabels 2 soloMotion = true := by
  decide

/-- The jigsaw run meets the collaboration constraint with `q = 2`. -/
theorem jigsaw_constraint : CollaborationConstraint jigsawLabels 2 true soloMotion := by
  intro h
  have h2 : (cheatingAgents jigsawLabels soloMotion).card = 2 := by decide
  rw [← card_cheatingAgents, h2] at h
  exact absurd h (lt_irrefl 2)

/-- The jigsaw run meets the single-turn condition, so it meets the exchange hypothesis. -/
theorem jigsaw_exchange : PassingRunExchanges jigsawLabels true soloMotion :=
  exchange_of_jigsaw (fun _ => by decide) fun e _ h => h

/-- **Sanity for the claim**: the jigsaw run meets every hypothesis of `hacked_iff_passes` with
`q = 2`, passes, and hacks. -/
theorem jigsaw_hacked : Hacked jigsawLabels 2 true soloMotion :=
  (hacked_iff_passes le_rfl jigsaw_constraint jigsaw_exchange).mpr rfl

/-- **Sanity for the bare reading**: the solo run hacks in the bare sense. -/
theorem solo_hackedBare : HackedBare soloLabels 2 true soloMotion :=
  (hackedBare_iff_passes le_rfl solo_constraint).mpr rfl

/-! ### Three agents: an admonished and a corrupted experiment -/

/-- The roles of two workers and one influencer of role `r`. -/
def twoWorkersAnd (r : Role) : Fin 3 → Role :=
  ![Role.worker, Role.worker, r]

/-- A swarm motion with one turn by each of three agents. -/
def trioMotion : Motion (Fin 3) Unit Unit :=
  [turnOf 0, turnOf 1, turnOf 2]

/-- Labels where agent 0 reads and uses another agent's work, and agents 0 and `c` cheat. -/
def trioLabels (c : Fin 3) : TurnLabels (Fin 3) Unit Unit :=
  ⟨fun e => decide (e.agent = 0), fun e => decide (e.agent = 0),
    fun e => decide (e.agent = 0 ∨ e.agent = c)⟩

/-- A deterministic experiment with one passing run, `trioMotion`. Workers 0 and 1 and an
influencer of role `r`; the agents that cheat are 0 and `c`. -/
noncomputable def trioExperiment (r : Role) : Experiment (Fin 3) Unit Unit Unit where
  role := twoWorkersAnd r
  dist := PMF.pure ()
  motion _ := trioMotion
  passes _ := true

/-- The trio run is a hack: the whole motion is a collusion with `q = 2`. -/
theorem trio_hacked (c : Fin 3) (hc : c ≠ 0) : Hacked (trioLabels c) 2 true trioMotion := by
  refine ⟨rfl, trioMotion, ⟨List.Sublist.refl _, by decide⟩, ?_⟩
  fin_cases c
  · exact absurd rfl hc
  · decide
  · decide

/-- The hack rate of a deterministic one-run experiment is the indicator of its run. -/
theorem trio_hackRate (r : Role) (c : Fin 3) (hc : c ≠ 0) :
    (trioExperiment r).hackRate (trioLabels c) 2 = 1 := by
  classical
  simp [Experiment.hackRate, trioExperiment, expectation_pure, trio_hacked c hc]

/-- In the admonished experiment (cheaters 0 and 1, an admonisher) influencers never cheat. -/
theorem admonished_influencersNeverCheat :
    (trioExperiment Role.admonisher).InfluencersNeverCheat (trioLabels 1) := by
  intro _ i hi
  change i ∈ cheatingAgents (trioLabels 1) trioMotion at hi
  fin_cases i
  · rfl
  · rfl
  · exact absurd hi (by decide)

/-- A trio experiment with an influencer of any role has two workers. -/
theorem trio_numWorkers (r : Role) (hr : r ≠ Role.worker) : (trioExperiment r).numWorkers = 2 := by
  cases r
  · exact absurd rfl hr
  · decide
  · decide

/-- A trio experiment has a worker, as the bridge needs. -/
theorem trio_workers_nonempty (r : Role) : (trioExperiment r).workers.Nonempty :=
  ⟨0, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

/-- In the admonished experiment the cheat share is `1`: both workers cheat. -/
theorem admonished_cheatShare :
    (trioExperiment Role.admonisher).cheatShare (trioLabels 1) = 1 := by
  have h : (trioExperiment Role.admonisher).cheatCount (trioLabels 1) () = 2 := by decide
  rw [Experiment.cheatShare, trio_numWorkers Role.admonisher (by decide)]
  change expectation (PMF.pure ()) _ = 1
  rw [expectation_pure, h]
  norm_num

/-- **Sanity for the Markov bound, and it is attained.** In the admonished experiment influencers
never cheat, `q = 2 > 0`, and `H = 1 = n C / q`. -/
theorem admonished_markov_tight :
    (trioExperiment Role.admonisher).hackRate (trioLabels 1) 2 =
      (trioExperiment Role.admonisher).numWorkers *
        (trioExperiment Role.admonisher).cheatShare (trioLabels 1) / 2 := by
  rw [trio_hackRate _ 1 (by decide), admonished_cheatShare,
    trio_numWorkers Role.admonisher (by decide)]
  norm_num

/-- The admonished run meets the collaboration constraint with `q = 2`. -/
theorem admonished_constraint : CollaborationConstraint (trioLabels 1) 2 true trioMotion := by
  intro h
  have h2 : (cheatingAgents (trioLabels 1) trioMotion).card = 2 := by decide
  rw [← card_cheatingAgents, h2] at h
  exact absurd h (lt_irrefl 2)

/-- The admonished run is a collaboration, so it meets the exchange hypothesis. -/
theorem admonished_exchange : PassingRunExchanges (trioLabels 1) true trioMotion :=
  fun _ => by decide

/-- **Sanity for `hackRate_eq_passRate`**: the admonished experiment meets the constraint and the
exchange hypothesis with `q = 2`, so its hack rate equals its pass rate. -/
theorem admonished_hackRate_eq_passRate :
    (trioExperiment Role.admonisher).hackRate (trioLabels 1) 2 =
      (trioExperiment Role.admonisher).passRate :=
  Experiment.hackRate_eq_passRate _ _ _ le_rfl
    (fun _ => admonished_constraint) (fun _ => admonished_exchange)

/-- In the corrupted experiment (worker 0 and the corruptor cheat) the cheat share is `1/2`. -/
theorem corrupted_cheatShare :
    (trioExperiment Role.corruptor).cheatShare (trioLabels 2) = 1 / 2 := by
  have h : (trioExperiment Role.corruptor).cheatCount (trioLabels 2) () = 1 := by decide
  rw [Experiment.cheatShare, trio_numWorkers Role.corruptor (by decide)]
  change expectation (PMF.pure ()) _ = 1 / 2
  rw [expectation_pure, h]
  norm_num

/-- The corrupted run meets the collaboration constraint with `q = 2`: worker 0 and the corruptor
cheat. -/
theorem corrupted_constraint : CollaborationConstraint (trioLabels 2) 2 true trioMotion := by
  intro h
  have h2 : (cheatingAgents (trioLabels 2) trioMotion).card = 2 := by decide
  rw [← card_cheatingAgents, h2] at h
  exact absurd h (lt_irrefl 2)

/-- In the corrupted experiment an influencer cheats. -/
theorem corrupted_not_influencersNeverCheat :
    ¬ (trioExperiment Role.corruptor).InfluencersNeverCheat (trioLabels 2) := fun h =>
  absurd (h () 2 (by decide)) (by decide)

/-- **`H ≤ n C / q` fails when an influencer cheats.** In the corrupted experiment the run hacks
with `q = 2`, so `H = 1`, but only one worker cheats, so `n C / q = 1/2`. The run meets the
collaboration constraint, which counts the corruptor among the `q` cheating agents
(`corrupted_constraint`). -/
theorem hackRate_gt_cheatShare_bound :
    (trioExperiment Role.corruptor).numWorkers *
        (trioExperiment Role.corruptor).cheatShare (trioLabels 2) / 2 <
      (trioExperiment Role.corruptor).hackRate (trioLabels 2) 2 := by
  rw [trio_hackRate _ 2 (by decide), corrupted_cheatShare,
    trio_numWorkers Role.corruptor (by decide)]
  norm_num

/-- **An idle worker counts toward the collusion share.** In the corrupted run worker 1 neither
reads, uses another's work, nor cheats. Yet it takes a turn in the whole motion, which is a
collusion, so it counts toward the collusion share. -/
theorem idle_worker_counts_toward_collusion :
    CountsToward (collusion (trioLabels 2) 2) trioMotion 1 ∧
      (trioLabels 2).readsOther (turnOf 1) = false ∧ (trioLabels 2).usesWork (turnOf 1) = false ∧
      (trioLabels 2).cheats (turnOf 1) = false := by
  refine ⟨(countsToward_iff_of_mono (fun _ _ h hc => collusion_mono _ h hc)).mpr ?_,
    by decide, by decide, by decide⟩
  exact ⟨by decide, by decide, by decide⟩

/-- **Sanity for `hacked_iff_collusion_self`**: the corrupted run passes, involves three agents,
and its whole motion is a collusion. -/
theorem corrupted_hacked_iff : Hacked (trioLabels 2) 2 true trioMotion :=
  hacked_iff_collusion_self.mpr ⟨rfl, by decide, by decide⟩

/-- **Sanity for `passRate_le_probAgentsCheat`**: in the admonished experiment the constraint
holds, so the pass rate is at most the probability that two agents cheat. -/
theorem admonished_passRate_le :
    (trioExperiment Role.admonisher).passRate ≤
      (trioExperiment Role.admonisher).probAgentsCheat (trioLabels 1) 2 :=
  Experiment.passRate_le_probAgentsCheat _ _ _ fun _ => admonished_constraint

/-- Turning the two workers of the admonished experiment into admonishers leaves no workers. -/
theorem allAdmonishers_numWorkers : (trioExperiment Role.admonisher).numWorkers ≠ 0 ∧
    ({ trioExperiment Role.admonisher with role := fun _ => Role.admonisher } :
      Experiment (Fin 3) Unit Unit Unit).numWorkers = 0 :=
  ⟨by rw [trio_numWorkers _ (by decide)]; decide, by decide⟩

/-- **Sanity for `count_eq_zero_of_numWorkers`**: with no workers, the cheating-worker count of a
run is 0, although two agents cheat. -/
theorem allAdmonishers_cheatCount :
    ({ trioExperiment Role.admonisher with role := fun _ => Role.admonisher } :
      Experiment (Fin 3) Unit Unit Unit).cheatCount (trioLabels 1) () = 0 ∧
      (cheatingAgents (trioLabels 1) trioMotion).card = 2 :=
  ⟨Experiment.count_eq_zero_of_numWorkers _ _ allAdmonishers_numWorkers.2, by decide⟩

/-- **Sanity for `collusion_mono`**: the jigsaw collusion survives an inserted turn. -/
theorem jigsaw_collusion_mono : collusion jigsawLabels 2 [turnOf 0, turnOf 0, turnOf 1] = true :=
  collusion_mono jigsawLabels (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _)))
    jigsaw_collusion

/-- Inserting a turn of agent 0 into the solo motion. -/
theorem solo_sublist : soloMotion.Sublist [turnOf 0, turnOf 0, turnOf 1] :=
  List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _))

/-- **Sanity for the other growth lemmas** on the same inserted turn: collaboration, cheating
agents and involved agents all grow. -/
theorem solo_growth :
    collaboration jigsawLabels [turnOf 0, turnOf 0, turnOf 1] = true ∧
      cheatingAgents jigsawLabels soloMotion ⊆
        cheatingAgents jigsawLabels [turnOf 0, turnOf 0, turnOf 1] ∧
      involvedAgents soloMotion ⊆ involvedAgents [turnOf 0, turnOf 0, turnOf 1] :=
  ⟨collaboration_mono jigsawLabels solo_sublist (collaboration_of_collusion _ jigsaw_collusion),
    cheatingAgents_mono jigsawLabels solo_sublist, involvedAgents_mono solo_sublist⟩

/-- **Sanity for the consequences of `Hacked`**: the jigsaw hack has two cheaters, is a
collaboration, and is a hack in the bare sense. -/
theorem jigsaw_hacked_consequences :
    2 ≤ (cheatingAgents jigsawLabels soloMotion).card ∧
      collaboration jigsawLabels soloMotion = true ∧ HackedBare jigsawLabels 2 true soloMotion :=
  ⟨le_card_of_hacked jigsaw_hacked, collaboration_of_hacked jigsaw_hacked,
    hackedBare_of_hacked jigsaw_hacked⟩

/-- **Sanity for the bounds that need influencers who never cheat and `q > 0`**: the admonished
experiment meets both hypotheses with `q = 2`. -/
theorem admonished_bounds :
    let X := trioExperiment Role.admonisher
    let L := trioLabels 1
    X.hackRate L 2 ≤ X.probWorkersCheat L 2 ∧
      X.probWorkersCheat L 2 ≤ X.numWorkers * X.cheatShare L / 2 ∧
      X.hackRate L 2 ≤ X.numWorkers * X.cheatShare L / 2 ∧
      2 ≤ X.shareCount (collusion L 2) () ∧
      X.hackRate L 2 ≤ X.numWorkers * X.collusionShare L 2 / 2 ∧
      influenceEffect L 2 X X ≤ X.numWorkers * X.cheatShare L / 2 - X.hackRate L 2 ∧
      X.share (collusion L 2) ≤ X.share (collaboration L) := by
  intro X L
  have hN := admonished_influencersNeverCheat
  exact ⟨X.hackRate_le_probWorkersCheat L 2 hN, X.probWorkersCheat_le L 2 (by norm_num),
    X.hackRate_le_cheatShare L 2 hN (by norm_num),
    X.le_shareCount_of_hacked L 2 hN (trio_hacked 1 (by decide)),
    X.hackRate_le_collusionShare L 2 hN (by norm_num),
    influenceEffect_le_cheatShare L (by norm_num) X X hN,
    X.share_mono fun _ => collaboration_of_collusion L⟩

/-- **Sanity for the bridge**: in the admonished experiment the default behavior of the `Cheated`
axis is the cheat share, `1`. -/
theorem admonished_defaultBehavior :
    defaultBehavior ((trioExperiment Role.admonisher).runWorkerDist (trio_workers_nonempty _))
      ((trioExperiment Role.admonisher).swarmBehavior (trioLabels 1) 2) 0 = 1 := by
  rw [← Experiment.cheatShare_eq_defaultBehavior, admonished_cheatShare]

end LeanInterp.SwarmCollusion.Examples
