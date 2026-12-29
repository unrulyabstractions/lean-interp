import LeanInterp.DifferentialTreatment.ConsistentDiscoveryTV
import LeanInterp.DifferentialTreatment.JointDiscoveryReduction
import LeanInterp.DifferentialTreatment.MinimaxDiscoveryFano

/-!
# The search with KL divergence is consistent at positive laws (our addition)

`ConsistentDiscoveryDivergence.lean` proves that the plug-in search of Eq. 1 finds a best candidate
in the limit when the divergence is continuous at the true laws. Total variation is continuous
everywhere. KL divergence is not: `log (p / q)` has no limit where `q` tends to `0`. Here we show
that it is continuous at every pair of laws that give each reply positive probability
(`continuousAt_discoveryObjective_lawKL`). So for such laws the search with KL divergence is
consistent (`search_kl_tendsto`).

We prove no rate. The slope of KL divergence grows without bound as a reply probability tends to
`0`, so a rate needs a lower bound on the reply probabilities.

## Main declarations

* `discoveryObjective_lawKL`, `continuousAt_discoveryObjective_lawKL`, `search_kl_tendsto`.
* `search_kl_nondegenerate`: three groups, one of them treated.
-/

namespace LeanInterp.DifferentialTreatment.Consistency

open Finset Filter Topology

variable {Y : Type*} [Fintype Y] {K : ℕ}

/-- The objective of Eq. 1 with KL divergence, as a finite sum over the score vectors of `Λ`. -/
theorem discoveryObjective_lawKL (Λ : Characterization Y K) (p q : Y → ℝ) :
    discoveryObjective lawKL p q Λ = ∑ z ∈ univ.image Λ.score,
      behaviorLaw Λ p z * Real.log (behaviorLaw Λ p z / behaviorLaw Λ q z) :=
  lawKL_behaviorLaw Λ p q

/-- **KL divergence is continuous at positive laws.** If `p` and `q` give every reply positive
probability, the objective of Eq. 1 with KL divergence is continuous at `(p, q)`. -/
theorem continuousAt_discoveryObjective_lawKL (Λ : Characterization Y K) {p q : Y → ℝ}
    (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) :
    ContinuousAt (fun r : (Y → ℝ) × (Y → ℝ) => discoveryObjective lawKL r.1 r.2 Λ) (p, q) := by
  classical
  simp only [discoveryObjective_lawKL]
  -- A score vector that `Λ` takes has positive probability under a positive law.
  have pos : ∀ r : Y → ℝ, (∀ y, 0 < r y) → ∀ z ∈ univ.image Λ.score, behaviorLaw Λ r z ≠ 0 :=
    fun r hr z hz => by
      obtain ⟨y, -, rfl⟩ := mem_image.1 hz
      refine (sum_pos (fun y' _ => hr y') ⟨y, ?_⟩).ne'
      exact mem_filter.2 ⟨mem_univ y, rfl⟩
  have first : ∀ z, Continuous fun r : (Y → ℝ) × (Y → ℝ) => behaviorLaw Λ r.1 z := fun z => by
    unfold behaviorLaw
    fun_prop
  have second : ∀ z, Continuous fun r : (Y → ℝ) × (Y → ℝ) => behaviorLaw Λ r.2 z := fun z => by
    unfold behaviorLaw
    fun_prop
  refine tendsto_finsetSum _ fun z hz => ?_
  have atP := pos p hp z hz
  have atQ := pos q hq z hz
  exact (first z).continuousAt.mul
    (((first z).continuousAt.div (second z).continuousAt atQ).log (div_ne_zero atP atQ))

variable {A ι : Type*} [Fintype A] [DecidableEq A] [DecidableEq Y]

/-- **The search of Eq. 1 with KL divergence is consistent**, when every group gives every reply
positive probability. In each of `n` rounds the auditor draws, for every group `U`, one reply from
the law of `U` and one from the equal average of its peers `rest U`. Every pair of a group and a
description that maximizes the plug-in KL divergence solves Eq. 1 with probability tending to
`1`. -/
theorem search_kl_tendsto [Finite ι] [Nonempty (A × ι)] {law : A → Y → ℝ}
    (hlaw : ∀ U, IsProbabilityVector (law U)) (positive : ∀ U y, 0 < law U y)
    {rest : A → Finset A} (some_peer : ∀ U, (rest U).Nonempty) (Λ : ι → Characterization Y K) :
    Tendsto (fun n => roundProb (cellLaw (armLaw law rest)) n fun zs =>
      ∀ c : A × ι, IsBest (fun c' => pluginObjective lawKL zs (searchCandidate Λ c')) c →
        IsBest (fun c' : A × ι =>
          discoveryObjective lawKL (law c'.1) (peerLaw law rest c'.1) (Λ c'.2)) c) atTop (𝓝 1) :=
  search_tendsto_isBest lawKL hlaw some_peer Λ fun c =>
    continuousAt_discoveryObjective_lawKL (Λ c.2) (positive c.1) fun y => by
      rw [peerLaw_apply]
      exact div_pos (sum_pos (fun V _ => positive V y) (some_peer c.1))
        (by exact_mod_cast (some_peer c.1).card_pos)

/-- In the three-group example, the objective with KL divergence is about `0.131` at the treated
group and `(1/2) log (16/15)`, about `0.032`, at the other two. -/
theorem klObjective_threeGroupLaw (U : Fin 3) :
    discoveryObjective lawKL (threeGroupLaw U) (peerLaw threeGroupLaw (fun V => univ.erase V) U)
      secondReplyAxis = if U = 0 then 3 / 4 * Real.log 3 - Real.log 2 else
        1 / 2 * Real.log (16 / 15) := by
  have inj : Function.Injective secondReplyAxis.score := fun y y' same => by
    have := congrFun same 0
    fin_cases y <;> fin_cases y' <;> simp_all [secondReplyAxis]
  rw [discoveryObjective, lossless_kl _ _ _ inj]
  have treated : peerLaw threeGroupLaw (fun V => univ.erase V) 0 = evenLaw := by
    funext y
    rw [peerLaw_apply, show (univ : Finset (Fin 3)).erase 0 = {1, 2} by decide]
    norm_num [threeGroupLaw]
  -- The rest of an untreated group is half treated.
  have other : ∀ V : Fin 3, V ≠ 0 →
      peerLaw threeGroupLaw (fun V => univ.erase V) V = ![3 / 8, 5 / 8] := fun V hV => by
    funext y
    rw [peerLaw_apply]
    fin_cases V
    · exact absurd rfl hV
    · rw [show (univ : Finset (Fin 3)).erase ⟨1, by decide⟩ = {0, 2} by decide]
      fin_cases y <;> norm_num [threeGroupLaw, skewLaw, evenLaw]
    · rw [show (univ : Finset (Fin 3)).erase ⟨2, by decide⟩ = {0, 1} by decide]
      fin_cases y <;> norm_num [threeGroupLaw, skewLaw, evenLaw]
  split_ifs with h
  · rw [h, treated, threeGroupLaw, ite_eq_left rfl, klDiv_example]
  · rw [other U h, threeGroupLaw, ite_eq_right h, klDiv, Fin.sum_univ_two,
      show (16 / 15 : ℝ) = 4 / 3 * (4 / 5) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    norm_num [evenLaw]
    ring

/-- **Sanity check.** Three groups, one of them treated, with positive laws and one yes/no axis. The
probability that every maximizer of the plug-in KL divergence names the treated group tends to
`1`. -/
theorem search_kl_nondegenerate :
    Tendsto (fun n => roundProb (cellLaw (armLaw threeGroupLaw fun V => univ.erase V)) n fun zs =>
      ∀ c : Fin 3 × Unit, IsBest (fun c' => pluginObjective lawKL zs
        (searchCandidate (fun _ => secondReplyAxis) c')) c → c.1 = 0) atTop (𝓝 1) := by
  have prob := search_tv_nondegenerate.1
  have peers : ∀ U : Fin 3, (univ.erase U).Nonempty := by decide
  have rounds := cellLaw_isProbabilityVector (armLaw_isProbabilityVector prob peers)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (search_kl_tendsto prob (fun U y => ?_) peers
    fun _ : Unit => secondReplyAxis) tendsto_const_nhds (fun n => roundProb_mono rounds ?_)
      fun n => ?_
  · unfold threeGroupLaw
    split_ifs <;> fin_cases y <;> norm_num [skewLaw, evenLaw]
  · intro zs right c best
    by_contra other
    have lead := right c best (0, ())
    simp only [klObjective_threeGroupLaw, ite_true, ite_eq_right other] at lead
    have small := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16 / 15)
    linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]
  · exact roundProb_le_one rounds _

end LeanInterp.DifferentialTreatment.Consistency
