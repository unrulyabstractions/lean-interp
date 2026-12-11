import LeanInterp.Homogenization.PopulationsDriftLaw

/-!
# Defaults at every memory state, and when a regularity is a norm
(Rios-Sialer, Appendix B.9.5 and B.9.7)

Appendix B.9.5 posits that the default behavior at the empty memory cannot predict the collective
outcome of a population, while the defaults at all memories can. We make this precise with a
minimal population: a chain of speakers. Each speaker hears the name of the previous speaker and
answers with the default behavior of its memory. The share of runs in which the last speaker
says the first name is the collective bias. A policy table that copies reproduces the individual
bias. Other tables with the same empty-memory default amplify it, create it from neutrality, or
reverse it. The created bias strengthens with the length of the chain.

Appendix B.9.7 states three behavioral tests of a norm (Table B.9). We state each test as a
proposition. The third test holds exactly when the Gini-Simpson index of the conventions across
runs is positive, which is the left side of the convention budget (Eq. B.42). Under the logistic
approximation of Eq. B.39 the third test, read strictly, holds at every finite `Γ_h`.

## Main declarations

* `MemoryPolicy`, `chainShare`: the chain population and its collective bias.
* `chainShare_copy`, `chainShare_emergence`, `chainShare_amplify`, `chainShare_reverse`.
* `collectiveBias_not_determined_by_empty`: the empty-memory default does not fix the outcome.
* `RegularityTest`, `SocialMaintenanceTest`, `MultipleEquilibriaTest`, `IsAxiomaticNorm`.
* `multipleEquilibria_iff_giniSimpson_pos`.
* `one_sub_favoredWinApprox`, `multipleEquilibria_logistic`, `tendsto_logisticLoss_atTop`.
-/

namespace LeanInterp.Homogenization

open Finset Filter Topology Real

/-! ### Appendix B.9.5: a chain of speakers with memory -/

/-- **A policy table on two names with one-name memory** (Appendix B.9.5). Each entry is the
probability of saying the first name, that is, the default behavior on the first axis at that
memory. The empty-memory entry is the individual bias. -/
structure MemoryPolicy where
  /-- The default at the empty memory: the individual bias. -/
  empty : ℝ
  /-- The default after hearing the first name. -/
  heardFirst : ℝ
  /-- The default after hearing the second name. -/
  heardSecond : ℝ
  /-- Each entry is a probability. -/
  empty_mem : empty ∈ Set.Icc (0 : ℝ) 1
  /-- Each entry is a probability. -/
  heardFirst_mem : heardFirst ∈ Set.Icc (0 : ℝ) 1
  /-- Each entry is a probability. -/
  heardSecond_mem : heardSecond ∈ Set.Icc (0 : ℝ) 1

/-- **The collective bias of a chain** (Appendix B.9.5). Speaker `0` has an empty memory. Speaker
`k + 1` hears speaker `k` and answers with the default of that memory. `chainShare pol k` is the
probability that speaker `k` says the first name. For a chain of `M` speakers the collective bias
is `chainShare pol (M - 1)`. -/
def chainShare (pol : MemoryPolicy) : ℕ → ℝ
  | 0 => pol.empty
  | k + 1 => chainShare pol k * pol.heardFirst + (1 - chainShare pol k) * pol.heardSecond

/-- The collective bias is a probability. -/
theorem chainShare_mem (pol : MemoryPolicy) (k : ℕ) : chainShare pol k ∈ Set.Icc (0 : ℝ) 1 := by
  induction k with
  | zero => exact pol.empty_mem
  | succ k ih =>
    obtain ⟨a0, a1⟩ := pol.heardFirst_mem
    obtain ⟨b0, b1⟩ := pol.heardSecond_mem
    obtain ⟨s0, s1⟩ := ih
    constructor <;> simp only [chainShare] <;> nlinarith

/-- **Copying reproduces the individual bias.** If a speaker repeats the name it heard, every
speaker says the first name with the empty-memory probability. -/
theorem chainShare_copy (pol : MemoryPolicy) (h1 : pol.heardFirst = 1) (h2 : pol.heardSecond = 0)
    (k : ℕ) : chainShare pol k = pol.empty := by
  induction k with
  | zero => rfl
  | succ k ih => simp [chainShare, ih, h1, h2]

/-- The copying table with a neutral individual bias. -/
noncomputable def copyPolicy : MemoryPolicy :=
  ⟨1 / 2, 1, 0, by norm_num, by norm_num, by norm_num⟩

/-- A table with neutral individuals that always keeps the first name and returns to neutral
after the second. -/
noncomputable def emergencePolicy : MemoryPolicy :=
  ⟨1 / 2, 1, 1 / 2, by norm_num, by norm_num, by norm_num⟩

/-- **A group can favor a name when single agents are neutral** (Appendix B.9.5, second
relation). Under `emergencePolicy` the collective bias of `k + 1` speakers is `1 - 2^{-(k+1)}`. -/
theorem chainShare_emergence (k : ℕ) : chainShare emergencePolicy k = 1 - (1 / 2) ^ (k + 1) := by
  induction k with
  | zero => norm_num [chainShare, emergencePolicy]
  | succ k ih =>
    simp only [chainShare, ih]
    norm_num [emergencePolicy]
    ring

/-- **The collective bias strengthens with group size** (Appendix B.9.5): under
`emergencePolicy` it rises strictly with the length of the chain. -/
theorem chainShare_emergence_strictMono : StrictMono (chainShare emergencePolicy) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [chainShare_emergence, chainShare_emergence, pow_succ (1 / 2 : ℝ) (k + 1)]
  have : (0 : ℝ) < (1 / 2) ^ (k + 1) := by positivity
  linarith

/-- The created bias tends to `1` as the chain grows: the last speaker almost surely says the
first name. -/
theorem tendsto_chainShare_emergence :
    Tendsto (chainShare emergencePolicy) atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have := h.const_sub 1
  rw [sub_zero] at this
  exact this.congr fun k => (chainShare_emergence k).symm

/-- A table whose individuals favor the first name and whose memory amplifies it. -/
noncomputable def amplifyPolicy : MemoryPolicy :=
  ⟨3 / 5, 1, 3 / 5, by norm_num, by norm_num, by norm_num⟩

/-- **A group can amplify the favored name** (Appendix B.9.5, first relation). With two
speakers the collective bias is `21/25`, above the individual bias `3/5`. -/
theorem chainShare_amplify :
    chainShare amplifyPolicy 1 = 21 / 25 ∧ amplifyPolicy.empty < chainShare amplifyPolicy 1 := by
  norm_num [chainShare, amplifyPolicy]

/-- A table whose individuals favor the first name and whose memory turns away from it. -/
noncomputable def reversePolicy : MemoryPolicy :=
  ⟨3 / 5, 3 / 5, 1 / 5, by norm_num, by norm_num, by norm_num⟩

/-- **A group can settle on the name single agents disfavor** (Appendix B.9.5, third
relation). Individuals say the first name with probability `3/5`. With two speakers the
collective bias is `11/25`, below one half. -/
theorem chainShare_reverse :
    1 / 2 < reversePolicy.empty ∧ chainShare reversePolicy 1 = 11 / 25 ∧
      chainShare reversePolicy 1 < 1 / 2 := by
  norm_num [chainShare, reversePolicy]

/-- **The default at the empty memory does not determine the collective outcome** (Appendix
B.9.5). Two tables share the empty-memory default `1/2` and give different collective biases.
The defaults at all memories are needed. -/
theorem collectiveBias_not_determined_by_empty :
    ∃ pol pol' : MemoryPolicy, pol.empty = pol'.empty ∧ chainShare pol 1 ≠ chainShare pol' 1 :=
  ⟨copyPolicy, emergencePolicy, rfl, by norm_num [chainShare, copyPolicy, emergencePolicy]⟩

/-! ### Appendix B.9.7: the three tests of a norm (Table B.9) -/

/-- **Regularity test** (Table B.9, first row). The spread of the trait across the population,
`Total_t` of Eq. B.35, is lower at round `T` than at round zero. -/
def RegularityTest (total : ℕ → ℝ) (T : ℕ) : Prop := total T < total 0

/-- **Social maintenance test** (Table B.9, second row). The spread falls in the run where agents
can affect each other's stakes (`w₀`) and does not fall in the run with that means removed
(`w_∅`). Both runs start from round zero. -/
def SocialMaintenanceTest (totalCoupled totalDecoupled : ℕ → ℝ) (T : ℕ) : Prop :=
  RegularityTest totalCoupled T ∧ ¬ RegularityTest totalDecoupled T

/-- **Multiple equilibria test** (Table B.9, third row). With `q i` the share of reruns that end
on name `i`, `1 - maxᵢ qᵢ > 0`: no name wins every rerun. -/
def MultipleEquilibriaTest {n : ℕ} (q : Fin n → ℝ) : Prop := ∀ i, q i < 1

/-- **An axiomatic norm** (Appendix B.9.7): a regularity that passes all three tests. -/
def IsAxiomaticNorm {n : ℕ} (totalCoupled totalDecoupled : ℕ → ℝ) (T : ℕ)
    (q : Fin n → ℝ) : Prop :=
  RegularityTest totalCoupled T ∧ SocialMaintenanceTest totalCoupled totalDecoupled T ∧
    MultipleEquilibriaTest q

/-- **The third test is a positive convention budget** (Appendix B.9.7). For a distribution of
conventions across reruns, no name wins every rerun exactly when the Gini-Simpson index
`1 - ∑ qᵢ²` is positive. That index is the left side of Eq. B.42. -/
theorem multipleEquilibria_iff_giniSimpson_pos {n : ℕ} {q : Fin n → ℝ}
    (hq : IsProbabilityVector q) : MultipleEquilibriaTest q ↔ 0 < giniSimpson q := by
  rw [giniSimpson_eq_sum hq.2]
  constructor
  · intro h
    obtain ⟨j, hj⟩ : ∃ j, 0 < q j := by
      by_contra hne
      push Not at hne
      have : ∑ i, q i ≤ 0 := sum_nonpos fun i _ => hne i
      linarith [hq.2]
    exact sum_pos' (fun i _ => mul_nonneg (hq.1 i) (by linarith [h i]))
      ⟨j, mem_univ j, mul_pos hj (by linarith [h j])⟩
  · intro hpos i
    by_contra hge
    push Not at hge
    have hi : q i = 1 := le_antisymm (hq.le_one i) hge
    have hrest : ∀ j, j ≠ i → q j = 0 := fun j hji => by
      have hsplit := add_sum_erase univ q (mem_univ i)
      rw [hq.2, hi] at hsplit
      have hzero : ∑ k ∈ univ.erase i, q k = 0 := by linarith
      exact (sum_eq_zero_iff_of_nonneg fun k _ => hq.1 k).1 hzero j
        (mem_erase.2 ⟨hji, mem_univ j⟩)
    have : ∑ j, q j * (1 - q j) = 0 := sum_eq_zero fun j _ => by
      by_cases hj : j = i
      · rw [hj, hi]; ring
      · rw [hrest j hj]; ring
    linarith

/-- Sanity check: a regularity that passes all three tests. The coupled spread falls from `1`
to `1/2`, the decoupled spread stays at `1`, and two names each win half of the reruns. -/
theorem isAxiomaticNorm_example :
    IsAxiomaticNorm (fun t => if t = 0 then 1 else 1 / 2) (fun _ => 1) 1
      (![1 / 2, 1 / 2] : Fin 2 → ℝ) := by
  refine ⟨by norm_num [RegularityTest], ⟨by norm_num [RegularityTest],
    by norm_num [RegularityTest]⟩, fun i => ?_⟩
  fin_cases i <;> norm_num

/-! ### The third test under the logistic approximation (Eq. B.39) -/

/-- The losing share is `1 / (1 + e^{Γ})`. -/
theorem one_sub_favoredWinApprox (Γ : ℝ) : 1 - favoredWinApprox Γ = 1 / (1 + exp Γ) := by
  unfold favoredWinApprox
  have h1 : 0 < 1 + exp (-Γ) := by positivity
  have h2 : 0 < 1 + exp Γ := by positivity
  have he : exp (-Γ) * exp Γ = 1 := by rw [← exp_add]; simp
  field_simp
  nlinarith [he]

/-- **Read strictly, the third test holds at every finite `Γ_h`** (Appendix B.9.7). Under the
logistic approximation both names win a positive share of reruns. The paper's verdict that the
test fails when `|Γ_h| ≫ 1` needs a tolerance on `1 - max_i q_i`. -/
theorem multipleEquilibria_logistic (Γ : ℝ) :
    MultipleEquilibriaTest (![favoredWinApprox Γ, 1 - favoredWinApprox Γ] : Fin 2 → ℝ) := by
  have hlose : 0 < 1 - favoredWinApprox Γ := by rw [one_sub_favoredWinApprox]; positivity
  have hwin : 0 < favoredWinApprox Γ := by unfold favoredWinApprox; positivity
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; linarith
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith

/-- **The losing share vanishes as the bias dominates** (Appendix B.9.7). As `Γ_h → ∞` the
share `1 - maxᵢ qᵢ` of the logistic approximation tends to `0`. -/
theorem tendsto_logisticLoss_atTop :
    Tendsto (fun Γ => 1 - favoredWinApprox Γ) atTop (𝓝 0) := by
  simp only [one_sub_favoredWinApprox]
  have h : Tendsto (fun Γ => 1 + exp Γ) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 tendsto_exp_atTop
  exact (h.inv_tendsto_atTop).congr fun Γ => by simp

end LeanInterp.Homogenization
