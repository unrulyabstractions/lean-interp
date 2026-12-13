import LeanInterp.SpectralHomogenization.PromptField
import LeanInterp.Homogenization.Profile

/-!
# A linear filter across prompts moves diversity from between to within

A **prompt kernel** `S` sends each prompt `x` to a law `S(x)` on prompts. **Filtering** a prompt
field by `S` replaces the response law at `x` by the mixture `∑ᵤ S(x, u) p(u)`. A kernel
smoother, a DeGroot channel and the filter `F(P)` of a learner all act this way. The kernel is
**stationary** for the prompt weight `π` when `πS = π`.

We prove target S2 (a) and (c) of the spectral design.

* A stationary filter keeps the pooled law. So it keeps the pooled default and the pooled
  `E[∂²]` (`filter_pooled_eq`, `filter_globalDefault_eq`).
* It never lowers within and never raises between (`within_le_filter_within`,
  `filter_between_le`). The gain in within equals the loss in between
  (`filter_within_sub_eq`). A linear filter therefore homogenizes only as monoculture: the
  prompts drift to one default while the pooled diversity stays put.
* It never makes the profiles peakier. A lower bound on every profile entropy survives the
  filter (`filter_profileEntropy_ge`). The prompt average of the concentration `κ = ∑ᵢ μᵢ²`
  never rises (`filter_avgConcentration_le`). With one-hot axes, the prompt average of the
  profile entropy never falls (`filter_avgProfileEntropy_ge`).

## Main declarations

* `PromptField.filter`, `PromptField.IsStationaryKernel`.
* `PromptField.filter_pooled_eq`, `PromptField.within_le_filter_within`,
  `PromptField.filter_between_le`, `PromptField.filter_within_sub_eq`.
* `PromptField.filter_profileEntropy_ge`, `PromptField.filter_avgConcentration_le`,
  `PromptField.filter_avgProfileEntropy_ge`.
* `PromptField.swapField_between`: a filter that erases all disagreement between two prompts.
-/

namespace LeanInterp.SpectralHomogenization

open LeanInterp LeanInterp.Homogenization Finset Real

variable {X Y : Type*} {n : ℕ}

namespace PromptField

/-- **Filtering a prompt field by a prompt kernel** `S`. The new law at prompt `x` draws a prompt
`u` from `S(x)` and answers as the old field does at `u`. In matrix form it is `p ↦ S p`. -/
noncomputable def filter (F : PromptField X Y) (S : X → PMF X) : PromptField X Y :=
  ⟨F.weight, fun x => (S x).bind F.law⟩

/-- **A stationary kernel** for the prompt weight `π`: drawing a prompt from `π` and moving it by
`S` gives `π` again. In matrix form this is `πS = π`. -/
def IsStationaryKernel (S : X → PMF X) (w : PMF X) : Prop :=
  w.bind S = w

/-- Filtering keeps the prompt weight. -/
@[simp] theorem filter_weight (F : PromptField X Y) (S : X → PMF X) :
    (F.filter S).weight = F.weight := rfl

/-- **A stationary filter keeps the pooled law.** Drawing a prompt from `π`, moving it by `S`
and answering there is the same as answering at a prompt drawn from `π`. -/
theorem filter_pooledLaw (F : PromptField X Y) {S : X → PMF X}
    (hS : IsStationaryKernel S F.weight) : (F.filter S).pooledLaw = F.pooledLaw := by
  change (F.weight.bind fun x => (S x).bind F.law) = F.weight.bind F.law
  rw [← PMF.bind_bind, hS]

/-- **S2 (a), conservation of the pooled diversity.** A stationary filter keeps the pooled
`E[∂²]`. -/
theorem filter_pooled_eq (F : PromptField X Y) {S : X → PMF X}
    (hS : IsStationaryKernel S F.weight) (B : BehaviorCharacterization Y n) :
    (F.filter S).pooled B = F.pooled B := by
  rw [pooled, pooled, filter_pooledLaw F hS]

/-- **S2 (a), conservation of the global default.** A stationary filter keeps the global default
`⟨B⟩(U)`: the default of the pooled law. -/
theorem filter_globalDefault_eq [Finite X] [Finite Y] (F : PromptField X Y) {S : X → PMF X}
    (hS : IsStationaryKernel S F.weight) (B : BehaviorCharacterization Y n) :
    (F.filter S).globalDefault B = F.globalDefault B := by
  have h := congrArg (fun P => defaultBehavior P B) (filter_pooledLaw F hS)
  simp only [pooledLaw, defaultBehavior_bind] at h
  exact h

/-- The default at a filtered prompt is the `S(x)`-average of the old defaults. -/
theorem filter_defaultBehavior [Finite X] [Finite Y] (F : PromptField X Y) (S : X → PMF X)
    (B : BehaviorCharacterization Y n) (x : X) (i : Fin n) :
    defaultBehavior ((F.filter S).law x) B i =
      expectation (S x) fun u => defaultBehavior (F.law u) B i := by
  simp only [filter, defaultBehavior_bind, globalDefaultBehavior]

/-- **S2 (a), within never falls.** At each prompt the filtered law is a mixture, and a mixture
is at least as diverse as the average of its parts (`withinPromptSpread_le_meanSqDeviance_bind`).
Averaging over `π` and using `πS = π` returns the old within. -/
theorem within_le_filter_within [Finite X] [Finite Y] (F : PromptField X Y) {S : X → PMF X}
    (hS : IsStationaryKernel S F.weight) (B : BehaviorCharacterization Y n) :
    F.within B ≤ (F.filter S).within B := by
  have hmix : ∀ x, withinPromptSpread (S x) F.law B ≤ meanSqDeviance ((S x).bind F.law) B :=
    fun x => withinPromptSpread_le_meanSqDeviance_bind (S x) F.law B
  have hold : F.within B = expectation F.weight fun x => withinPromptSpread (S x) F.law B := by
    simp only [within, withinPromptSpread]
    rw [← expectation_bind, hS]
  rw [hold]
  exact expectation_mono' F.weight hmix

/-- **S2 (a), the transfer.** The gain in within equals the loss in between: a stationary
filter moves diversity from between to within and creates none. -/
theorem filter_within_sub_eq [Finite X] [Finite Y] (F : PromptField X Y) {S : X → PMF X}
    (hS : IsStationaryKernel S F.weight) (B : BehaviorCharacterization Y n) :
    (F.filter S).within B - F.within B = F.between B - (F.filter S).between B := by
  have h1 := pooled_eq_within_add_between (F.filter S) B
  have h2 := pooled_eq_within_add_between F B
  rw [filter_pooled_eq F hS] at h1
  linarith

/-- **S2 (a), between never rises.** A stationary filter can only shrink the disagreement of the
per-prompt defaults. -/
theorem filter_between_le [Finite X] [Finite Y] (F : PromptField X Y) {S : X → PMF X}
    (hS : IsStationaryKernel S F.weight) (B : BehaviorCharacterization Y n) :
    (F.filter S).between B ≤ F.between B := by
  linarith [filter_within_sub_eq F hS B, within_le_filter_within F hS B]

/-! ### Peakiness never rises under a filter -/

section Peakiness

/-- **Entropy of a mixture.** The Shannon entropy of a mixture of nonnegative vectors is at
least the weighted average of their entropies. This is Jensen's inequality for the concave
function `-t log t`, applied coordinate by coordinate. -/
theorem shannonEntropy_mixture_ge {ι A : Type*} [Fintype A] (s : Finset ι) (w : ι → ℝ)
    (q : ι → A → ℝ) (hw0 : ∀ u ∈ s, 0 ≤ w u) (hw1 : ∑ u ∈ s, w u = 1)
    (hq : ∀ u ∈ s, ∀ a, 0 ≤ q u a) :
    ∑ u ∈ s, w u * shannonEntropy (q u) ≤ shannonEntropy fun a => ∑ u ∈ s, w u * q u a := by
  simp only [shannonEntropy, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  have h := Real.concaveOn_negMulLog.le_map_sum hw0 hw1 fun u hu => Set.mem_Ici.2 (hq u hu a)
  simpa only [smul_eq_mul] using h

/-- Over a finite type, the weights of a law add up to one. -/
theorem sum_toReal_eq_one [Fintype X] (P : PMF X) : ∑ u, (P u).toReal = 1 := by
  have h := expectation_const P 1
  rw [expectation_eq_sum] at h
  simpa using h

/-- **A lower bound on profile entropy survives the filter.** If every prompt's default has
positive total and profile entropy at least `h`, the same holds after any filter. The filtered
profile is a mixture of the old profiles, with weights `S(x, u) sᵤ / s'`. This holds for any
characterization and any kernel; stationarity is not needed. -/
theorem filter_profileEntropy_ge [Finite X] [Finite Y] (F : PromptField X Y) (S : X → PMF X)
    (B : BehaviorCharacterization Y n) {h : ℝ}
    (hpos : ∀ u, 0 < ∑ i, defaultBehavior (F.law u) B i)
    (hge : ∀ u, h ≤ profileEntropy (defaultBehavior (F.law u) B)) (x : X) :
    h ≤ profileEntropy (defaultBehavior ((F.filter S).law x) B) := by
  have := Fintype.ofFinite X
  set μ : X → Fin n → ℝ := fun u => defaultBehavior (F.law u) B
  set s : X → ℝ := fun u => ∑ i, μ u i
  set σ : X → ℝ := fun u => (S x u).toReal
  have hσ0 : ∀ u, 0 ≤ σ u := fun u => ENNReal.toReal_nonneg
  have hσ1 : ∑ u, σ u = 1 := sum_toReal_eq_one (S x)
  have hfil : defaultBehavior ((F.filter S).law x) B = fun i => ∑ u, σ u * μ u i := by
    funext i
    rw [filter_defaultBehavior, expectation_eq_sum]
  set s' := ∑ u, σ u * s u
  have hs' : 0 < s' := by
    obtain ⟨u, hu⟩ : ∃ u, σ u ≠ 0 := by
      by_contra hc
      push Not at hc
      simp [hc] at hσ1
    exact sum_pos' (fun v _ => mul_nonneg (hσ0 v) (hpos v).le)
      ⟨u, mem_univ _, mul_pos (lt_of_le_of_ne (hσ0 u) (Ne.symm hu)) (hpos u)⟩
  set w : X → ℝ := fun u => σ u * s u / s'
  have hw0 : ∀ u ∈ univ, 0 ≤ w u := fun u _ => div_nonneg (mul_nonneg (hσ0 u) (hpos u).le) hs'.le
  have hw1 : ∑ u ∈ univ, w u = 1 := by
    simp only [w, ← sum_div]
    exact div_self hs'.ne'
  have hsum : ∑ i, (∑ u, σ u * μ u i) = s' := by
    rw [sum_comm]
    simp only [s', s, mul_sum]
  have hprof : profile (fun i => ∑ u, σ u * μ u i) = fun i => ∑ u, w u * profile (μ u) i := by
    funext i
    simp only [profile, hsum, w]
    rw [sum_div]
    refine sum_congr rfl fun u _ => ?_
    have hu : ∑ j, μ u j ≠ 0 := (hpos u).ne'
    rw [show s u = ∑ j, μ u j from rfl]
    field_simp
  have hq : ∀ u ∈ univ, ∀ i, 0 ≤ profile (μ u) i := fun u _ i =>
    div_nonneg (defaultBehavior_mem_Icc _ B i).1 (hpos u).le
  have hjensen := shannonEntropy_mixture_ge univ w (fun u => profile (μ u)) hw0 hw1 hq
  rw [hfil, profileEntropy, hprof]
  refine le_trans ?_ hjensen
  calc h = ∑ u, w u * h := by rw [← sum_mul, hw1, one_mul]
    _ ≤ ∑ u, w u * shannonEntropy (profile (μ u)) :=
        sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hge u) (hw0 u hu)

/-- **Concentration** `κ(x) = ∑ᵢ μₓᵢ²` of the default at one prompt (Appendix B.9.4). It is
large when the default sits on few axes. -/
noncomputable def concentrationAt [Finite Y] (F : PromptField X Y)
    (B : BehaviorCharacterization Y n) (x : X) : ℝ :=
  ∑ i, defaultBehavior (F.law x) B i ^ 2

/-- **S2 (c), the average concentration never rises.** Under a stationary filter the
`π`-average of `κ` cannot grow. The square is convex, so the concentration of a mixture of
defaults is at most the average of their concentrations. -/
theorem filter_avgConcentration_le [Finite X] [Finite Y] (F : PromptField X Y)
    {S : X → PMF X} (hS : IsStationaryKernel S F.weight) (B : BehaviorCharacterization Y n) :
    expectation F.weight ((F.filter S).concentrationAt B) ≤
      expectation F.weight (F.concentrationAt B) := by
  have := Fintype.ofFinite X
  have hpt : ∀ x, (F.filter S).concentrationAt B x ≤
      expectation (S x) (F.concentrationAt B) := fun x => by
    simp only [concentrationAt, filter_defaultBehavior, expectation_eq_sum, mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    have h := (convexOn_pow 2).map_sum_le (t := univ) (w := fun u => (S x u).toReal)
      (p := fun u => defaultBehavior (F.law u) B i) (fun u _ => ENNReal.toReal_nonneg)
      (sum_toReal_eq_one (S x)) fun u _ => Set.mem_Ici.2 (defaultBehavior_mem_Icc _ B i).1
    simpa only [smul_eq_mul] using h
  calc expectation F.weight ((F.filter S).concentrationAt B)
      ≤ expectation F.weight fun x => expectation (S x) (F.concentrationAt B) :=
        expectation_mono' F.weight hpt
    _ = expectation F.weight (F.concentrationAt B) := by rw [← expectation_bind, hS]

/-- **S2 (c), one-hot axes: the average profile entropy never falls.** With one-hot axes every
default is a probability vector, so its profile is itself. The profile entropy of a mixture is
at least the average entropy (`shannonEntropy_mixture_ge`), and `πS = π` closes the average. For
general axes the average can fall (205 of 5000 random cases in the design's check); only the
lower bound of `filter_profileEntropy_ge` survives. -/
theorem filter_avgProfileEntropy_ge [Finite X] [Finite Y] (F : PromptField X Y)
    {S : X → PMF X} (hS : IsStationaryKernel S F.weight) {B : BehaviorCharacterization Y n}
    (hB : IsOneHot B) :
    expectation F.weight (fun x => profileEntropy (defaultBehavior (F.law x) B)) ≤
      expectation F.weight fun x => profileEntropy (defaultBehavior ((F.filter S).law x) B) := by
  have := Fintype.ofFinite X
  have hsum : ∀ P : PMF Y, ∑ i, defaultBehavior P B i = 1 := fun P => by
    have := Fintype.ofFinite Y
    simp only [defaultBehavior, expectation_eq_sum]
    rw [sum_comm]
    simp only [← mul_sum, hB.sum_score, mul_one]
    exact sum_toReal_eq_one P
  have hprof : ∀ P : PMF Y, profile (defaultBehavior P B) = defaultBehavior P B := fun P => by
    funext i
    rw [profile, hsum P, div_one]
  have hpt : ∀ x, expectation (S x) (fun u => profileEntropy (defaultBehavior (F.law u) B)) ≤
      profileEntropy (defaultBehavior ((F.filter S).law x) B) := fun x => by
    have hfil : defaultBehavior ((F.filter S).law x) B =
        fun i => ∑ u, (S x u).toReal * defaultBehavior (F.law u) B i := by
      funext i
      rw [filter_defaultBehavior, expectation_eq_sum]
    simp only [profileEntropy, hprof, expectation_eq_sum]
    rw [hfil]
    exact shannonEntropy_mixture_ge univ _ _ (fun u _ => ENNReal.toReal_nonneg)
      (sum_toReal_eq_one (S x)) fun u _ i => (defaultBehavior_mem_Icc _ B i).1
  calc expectation F.weight (fun x => profileEntropy (defaultBehavior (F.law x) B))
      = expectation F.weight fun x =>
          expectation (S x) fun u => profileEntropy (defaultBehavior (F.law u) B) := by
        rw [← expectation_bind, hS]
    _ ≤ _ := expectation_mono' F.weight hpt

end Peakiness

/-! ### A filter that erases all disagreement -/

/-- **The averaging kernel**: from every prompt, jump to a prompt drawn from `π`. It is
stationary for `π`, and it is the strongest low-pass filter. -/
noncomputable def averagingKernel (w : PMF X) : X → PMF X := fun _ => w

/-- The averaging kernel is stationary for its own weight. -/
theorem isStationaryKernel_averagingKernel (w : PMF X) :
    IsStationaryKernel (averagingKernel w) w := by
  unfold IsStationaryKernel averagingKernel
  exact PMF.bind_const w w

/-- **The averaging filter erases between.** After it every prompt answers with the pooled law,
so the per-prompt defaults agree. -/
theorem averagingKernel_between [Finite X] [Finite Y] (F : PromptField X Y)
    (B : BehaviorCharacterization Y n) :
    (F.filter (averagingKernel F.weight)).between B = 0 := by
  have hg := filter_globalDefault_eq F (isStationaryKernel_averagingKernel F.weight) B
  have hx : ∀ x, defaultBehavior ((F.filter (averagingKernel F.weight)).law x) B =
      F.globalDefault B := fun x => by
    simp only [filter, averagingKernel, defaultBehavior_bind]
    rfl
  have hzero : ∀ x, rms (fun i => defaultBehavior ((F.filter (averagingKernel F.weight)).law x)
      B i - (F.filter (averagingKernel F.weight)).globalDefault B i) ^ 2 = 0 := fun x => by
    rw [hx, hg]
    simp [rms]
  simp only [between, betweenPromptSpread]
  simp only [globalDefault] at hzero
  simp only [hzero, expectation_const]

/-- **Sanity: the coin field of `PromptField.lean` loses all its between under averaging.**
Between falls from `4/25` to `0`, and within rises from `9/100` to the pooled `1/4`. -/
theorem coinField_averaged :
    let F : PromptField Bool Bool := ⟨uniformResponses Bool, modelB⟩
    (F.filter (averagingKernel F.weight)).between evenSplit = 0 ∧
      (F.filter (averagingKernel F.weight)).within evenSplit = 1 / 4 := by
  intro F
  have hb := averagingKernel_between F evenSplit
  have hp := filter_pooled_eq F (isStationaryKernel_averagingKernel F.weight) evenSplit
  have hsplit := pooled_eq_within_add_between (F.filter (averagingKernel F.weight)) evenSplit
  obtain ⟨-, -, hpool⟩ := coinField_split
  refine ⟨hb, ?_⟩
  linarith

end PromptField

end LeanInterp.SpectralHomogenization
