import LeanInterp.DifferentialTreatment.ConsistentDiscoveryTV
import LeanInterp.DifferentialTreatment.JointDiscoveryUniquenessExamples

/-!
# The sampled joint search, and why it needs a unique group (CDT paper, Section 3, Eq. 1)

An auditor does not know the reply laws. The auditor samples replies, computes the total variation
of every allowed triple `(G, U, Λ)` from the samples, and **reports** a triple with the largest
value. We ask when the reported group is the group `U*` of the population problem. The set `H` is
finite here, and the rest of a group is the equal average of the other groups.

**Sampling model.** In each of `n` independent rounds we draw, for every choice `(G, U)`, one reply
from the law of `U` and one reply from the law of its rest in `G`.

* **No uniqueness assumed** (`joint_search_consistent`). With probability tending to one, every
  reported triple solves the joint problem. When two groups tie, this does not say which one is
  reported.
* **A unique group** (`joint_search_names_unique_group`). Suppose every solution names the group
  `U*`. Then the reported group is `U*` with probability tending to one.
* **A group margin** (`joint_search_wrong_group_le`). Suppose `U*` leads every other group by `γ` in
  total variation, and `H` contains a one-to-one characterization. Then we bound the chance of
  reporting another group at every `n`, and the bound decays like `exp(-n γ² / 8)`.

The proofs apply `ConsistentDiscoveryTV.lean`, with the choices `(G, U)` in the role of its groups.

## Main declarations

* `peerChoices`, `restLaw_peerChoices`: the other groups of the same grouping.
* `jointRoundLaw`, `IsReported`: the sampling model and the report.
* `joint_search_consistent`, `joint_search_names_unique_group`, `joint_search_wrong_group_le`.
* `joint_search_nondegenerate`: a sanity check with three groups.
-/

namespace LeanInterp.DifferentialTreatment

open Finset Filter Topology
open Consistency (roundProb roundProb_mono roundProb_le_one IsBest HasMargin pluginObjective
  searchCandidate pooledArmLaw pooledArmLaw_isProbabilityVector search_tv_tendsto
  search_tv_wrong_le)

variable {X Y ι : Type*} [Fintype X] [DecidableEq X] {K : ℕ}

/-! ### Every choice with its own rest -/

/-- There are finitely many choices `(G, U)` with `G ∈ 𝒢` and `U ∈ G`. -/
noncomputable instance (𝒢 : Set (Grouping X)) : Fintype (groupChoices 𝒢) := Fintype.ofFinite _

/-- Choices can be compared, by classical logic. -/
noncomputable instance (𝒢 : Set (Grouping X)) : DecidableEq (groupChoices 𝒢) := Classical.decEq _

open scoped Classical in
/-- The **peers** of a choice `(G, U)`: the choices `(G, V)` with the same grouping and another
group. -/
noncomputable def peerChoices (𝒢 : Set (Grouping X)) (c : groupChoices 𝒢) :
    Finset (groupChoices 𝒢) :=
  univ.filter fun c' => c'.val.1 = c.val.1 ∧ c'.val.2 ≠ c.val.2

/-- A sum over the peers of `(G, U)` is a sum over the other groups of `G`. -/
theorem sum_peerChoices (𝒢 : Set (Grouping X)) (c : groupChoices 𝒢) (f : Finset X → ℝ) :
    ∑ c' ∈ peerChoices 𝒢 c, f c'.val.2 = ∑ V ∈ c.val.1.parts.erase c.val.2, f V := by
  classical
  refine sum_bij (fun c' _ => c'.val.2) (fun c' h => ?_) (fun a ha b hb same => ?_)
    (fun V hV => ⟨⟨(c.val.1, V), c.property.1, mem_of_mem_erase hV⟩, ?_, rfl⟩) fun _ _ => rfl
  · simp only [peerChoices, mem_filter, mem_univ, true_and] at h
    exact mem_erase.2 ⟨h.2, h.1 ▸ c'.property.2⟩
  · simp only [peerChoices, mem_filter, mem_univ, true_and] at ha hb
    exact Subtype.ext (Prod.ext (ha.1.trans hb.1.symm) same)
  · simp only [peerChoices, mem_filter, mem_univ, true_and]
    exact ne_of_mem_erase hV

/-- Every choice has a peer, since a grouping has at least two groups. -/
theorem peerChoices_nonempty (𝒢 : Set (Grouping X)) (c : groupChoices 𝒢) :
    (peerChoices 𝒢 c).Nonempty := by
  classical
  obtain ⟨V, hV⟩ := c.val.1.erase_nonempty c.val.2
  refine ⟨⟨(c.val.1, V), c.property.1, mem_of_mem_erase hV⟩, ?_⟩
  simp only [peerChoices, mem_filter, mem_univ, true_and]
  exact ne_of_mem_erase hV

/-- The equal average over the peers of `(G, U)` is the reply law of the rest of `U` in `G`, with
equal weights. -/
theorem restLaw_peerChoices (𝒢 : Set (Grouping X)) (p : Finset X → Y → ℝ) (c : groupChoices 𝒢) :
    Consistency.restLaw (fun c : groupChoices 𝒢 => p c.val.2) (peerChoices 𝒢) c =
      restLaw (fun _ => 1) p c.val.1 c.val.2 := by
  funext y
  have count := sum_peerChoices 𝒢 c fun _ => 1
  rw [sum_const, nsmul_eq_mul, mul_one] at count
  rw [Consistency.restLaw, restLaw, sum_peerChoices 𝒢 c fun V => p V y, count]
  simp only [one_mul]

/-! ### The sampled search -/

variable [Fintype Y] [DecidableEq Y]

/-- The law of **one round**: for every choice `(G, U)`, one reply from the law of `U` and one from
the law of its rest in `G`, all independent. -/
noncomputable def jointRoundLaw (p : Finset X → Y → ℝ) (𝒢 : Set (Grouping X)) :
    (groupChoices 𝒢 × Bool → Y) → ℝ :=
  cellLaw (pooledArmLaw (fun c : groupChoices 𝒢 => p c.val.2) (peerChoices 𝒢))

/-- A choice and a characterization are **reported** on the sampled rounds `zs` when no other pair
has a larger total variation between the empirical laws. -/
def IsReported {𝒢 : Set (Grouping X)} (Λ : ι → Characterization Y K) {n : ℕ}
    (zs : Fin n → groupChoices 𝒢 × Bool → Y) (c : groupChoices 𝒢 × ι) : Prop :=
  IsBest (fun c' => pluginObjective lawTV zs (searchCandidate Λ c')) c

variable {𝒢 : Set (Grouping X)} {p : Finset X → Y → ℝ}

/-- **The sampled joint search is consistent.** Let `𝒢` be any nonempty set of groupings and `H` a
finite set of characterizations, listed by `Λ`. With probability tending to one, every reported
triple solves the joint problem for total variation and equal weights. -/
theorem joint_search_consistent [Finite ι] [Nonempty ι] (h𝒢 : 𝒢.Nonempty)
    (hp : ∀ U : Finset X, U.Nonempty → IsProbabilityVector (p U)) (Λ : ι → Characterization Y K) :
    Tendsto (fun n => roundProb (jointRoundLaw p 𝒢) n fun zs => ∀ c, IsReported Λ zs c →
      IsJointOptimum lawTV (fun _ => 1) p 𝒢 (Set.range Λ) c.1.val (Λ c.2)) atTop (𝓝 1) := by
  have : Nonempty (groupChoices 𝒢) := (groupChoices_nonempty h𝒢).to_subtype
  have laws : ∀ c : groupChoices 𝒢, IsProbabilityVector (p c.val.2) := fun c =>
    hp _ (c.val.1.nonempty_of_mem_parts c.property.2)
  have arms := cellLaw_isProbabilityVector
    (pooledArmLaw_isProbabilityVector laws (peerChoices_nonempty 𝒢))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (search_tv_tendsto laws (peerChoices_nonempty 𝒢) Λ) tendsto_const_nhds
    (fun n => roundProb_mono arms fun zs all c best => ?_) fun n => roundProb_le_one arms _
  refine ⟨⟨c.1.property, ⟨c.2, rfl⟩⟩, ?_⟩
  rintro c' hc' _ ⟨h', rfl⟩
  simpa only [restLaw_peerChoices, jointObjective] using all c best (⟨c', hc'⟩, h')

/-- **With a unique group, the report names it.** Suppose every solution of the joint problem names
the group `U`. Then every reported triple names `U` with probability tending to one. The
characterization need not be unique. -/
theorem joint_search_names_unique_group [Finite ι] [Nonempty ι] (h𝒢 : 𝒢.Nonempty)
    (hp : ∀ U : Finset X, U.Nonempty → IsProbabilityVector (p U)) (Λ : ι → Characterization Y K)
    {U : Finset X} (unique : ∀ c Λ', IsJointOptimum lawTV (fun _ => 1) p 𝒢 (Set.range Λ) c Λ' →
      c.2 = U) :
    Tendsto (fun n => roundProb (jointRoundLaw p 𝒢) n fun zs => ∀ c, IsReported Λ zs c →
      c.1.val.2 = U) atTop (𝓝 1) := by
  have arms := cellLaw_isProbabilityVector (pooledArmLaw_isProbabilityVector
    (fun c : groupChoices 𝒢 => hp _ (c.val.1.nonempty_of_mem_parts c.property.2))
    (peerChoices_nonempty 𝒢))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (joint_search_consistent h𝒢 hp Λ)
    tendsto_const_nhds (fun n => roundProb_mono arms fun _ all c best => unique _ _ (all c best))
    fun n => roundProb_le_one arms _

/-- **With a group margin, the error decays exponentially.** Let the choice `c₀` have margin `γ` in
total variation between reply laws, and let some characterization in `H` be one-to-one. Suppose
every characterization in `H` gives at most `m` score vectors. Then the chance that some reported
triple names another group than `c₀` is at most `N L 2^(m + 1) exp(-n γ² / 8)`. Here `N` is the
number of choices `(G, U)` and `L` is the length of the list `Λ`. -/
theorem joint_search_wrong_group_le [Fintype ι]
    (hp : ∀ U : Finset X, U.Nonempty → IsProbabilityVector (p U)) (Λ : ι → Characterization Y K)
    {h₀ : ι} (inj : Function.Injective (Λ h₀).score) {m : ℕ}
    (scores : ∀ h, #(univ.image (Λ h).score) ≤ m) {c₀ : Grouping X × Finset X}
    (hc₀ : c₀ ∈ groupChoices 𝒢) {γ : ℝ} (hγ : 0 ≤ γ)
    (margin : HasGroupMargin totalVariationDist (fun _ => 1) p 𝒢 c₀ γ) (n : ℕ) :
    roundProb (jointRoundLaw p 𝒢) n (fun zs => ∃ c, c.1.val.2 ≠ c₀.2 ∧ IsReported Λ zs c) ≤
      Fintype.card (groupChoices 𝒢) * Fintype.card ι * 2 ^ (m + 1) *
        Real.exp (-(n * (γ ^ 2 / 8))) := by
  have model : IsGroupModel (fun _ => 1) p := ⟨fun _ _ => one_pos, hp⟩
  refine search_tv_wrong_le (S := {c | c.1.val.2 = c₀.2})
    (fun c : groupChoices 𝒢 => hp _ (c.val.1.nonempty_of_mem_parts c.property.2))
    (peerChoices_nonempty 𝒢) Λ scores hγ ⟨(⟨c₀, hc₀⟩, h₀), fun c other => ?_⟩ n
  simpa only [restLaw_peerChoices, jointObjective] using
    margin.jointObjective_add_le model dataProcessing_tv lossless_tv (fun _ _ => trivial) inj
      c.1.property other (Λ c.2)

/-- **Sanity check.** In the three-group example, let `H` hold the one-to-one characterization
alone. Group `2` has margin `1/8`, so the hypotheses of the three theorems hold. The report names
group `2` with probability tending to one. After `n` rounds the chance of another group is at most
`24 exp(-n / 512)`. -/
theorem joint_search_nondegenerate :
    let p := groupLaw (fun _ => 1) threeGroupModel
    let 𝒢 : Set (Grouping (Fin 3)) := {finestGrouping (by simp)}
    let Λ := fun _ : Unit => injectiveAxes (Fin 2) 1
    Tendsto (fun n => roundProb (jointRoundLaw p 𝒢) n fun zs => ∀ c, IsReported Λ zs c →
        c.1.val.2 = {2}) atTop (𝓝 1) ∧
      ∀ n, roundProb (jointRoundLaw p 𝒢) n (fun zs => ∃ c, c.1.val.2 ≠ {2} ∧ IsReported Λ zs c) ≤
        24 * Real.exp (-(n / 512)) := by
  intro p 𝒢 Λ
  have hp : ∀ U : Finset (Fin 3), U.Nonempty → IsProbabilityVector (p U) :=
    (isGroupModel_one (fun _ => one_pos) threeGroupModel_isProbabilityVector).law
  have inj := injectiveAxes_injective (Y := Fin 2) Nat.one_pos
  have margin := uniqueSolution_nondegenerate.2
  have best : (finestGrouping (X := Fin 3) (by simp), {2}) ∈ groupChoices 𝒢 :=
    mem_groupChoices_finest.2 ⟨2, rfl⟩
  constructor
  · -- The margin makes the group of every solution unique.
    exact joint_search_names_unique_group (Set.singleton_nonempty _) hp Λ fun c Λ' opt =>
      IsJointOptimum.group_eq_of_margin ⟨fun _ _ => one_pos, hp⟩ dataProcessing_tv lossless_tv
        (fun _ _ => trivial) (Set.mem_range_self ()) inj (by norm_num) best margin opt
  · intro n
    -- There are three choices, one characterization and at most two scores.
    have choices : Fintype.card (groupChoices 𝒢) = 3 := by
      have bij : Function.Bijective fun x : Fin 3 =>
          (⟨(finestGrouping (by simp), {x}), mem_groupChoices_finest.2 ⟨x, rfl⟩⟩ :
            groupChoices 𝒢) := by
        refine ⟨fun x x' same => ?_, fun c => ?_⟩
        · simpa using congrArg (fun c : groupChoices 𝒢 => c.val.2) same
        · obtain ⟨x, hx⟩ := mem_groupChoices_finest.1 c.property
          exact ⟨x, Subtype.ext hx.symm⟩
      rw [← Fintype.card_of_bijective bij, Fintype.card_fin]
    have bound := joint_search_wrong_group_le hp Λ (h₀ := ()) inj (m := 2)
      (fun _ => card_image_le.trans (by simp)) best (by norm_num) margin n
    refine bound.trans_eq ?_
    rw [choices, Fintype.card_unit]
    norm_num
    ring_nf

end LeanInterp.DifferentialTreatment
