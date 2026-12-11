import Mathlib

/-!
# Generation in the limit with hallucination

Paper: Panigrahi, Wei and Zhang, "Hallucination Rates in Language Generation"
(arXiv 2607.23361), Section 2, and Kleinberg and Mullainathan, "Language generation in the limit"
(NeurIPS 2024).

**Plain intuition.** An adversary secretly picks a language `K` (a set of strings) from a known
collection `C` and shows its strings one at a time, never repeating one, until every string of `K`
has appeared. After each string, a **generator** must name a new string. The output at a time step
is **correct** if it lies in `K` and has not been shown yet. Kleinberg and Mullainathan ask for
finitely many wrong steps. The paper asks only that wrong steps be a small fraction of all steps.
The **hallucination rate** is the long-run fraction of wrong steps. Rate `0` still allows
infinitely many wrong steps, as long as they are sparse.

## Conventions

`U` is the universe. Its elements are called strings, and a language is a set of strings. A wrong
step is also called an error or a hallucination. `atTop` means as `t → ∞`. At `t = 0` the error
fraction divides by zero, which Lean reads as `0`. The paper writes `V` for the set of correct
steps and `W_t` for the wrong steps among `1, …, t`.

Time steps are `1, 2, 3, …`, as in the paper. The adversary's enumeration is `e : ℕ → U`, so the
paper's `x_t` is `e (t - 1)`. After `t` examples the generator sees the list
`prefixList e t = [e 0, …, e (t-1)]` and outputs `z_t`. A generator is a function from lists to
strings whose output is never an earlier example (Definition 2.1).

## Main declarations

* `IsEnumeration K e`: `e` lists every string of `K` exactly once (the paper's adversary).
* `Generator U`: a generator algorithm (Definition 2.1).
* `Correct K e G t`: the output at step `t` is a correct unseen string of `K`.
* `errorCount K e G t`: the number `|W_t|` of wrong steps up to time `t`.
* `Generator.RateAtMost G C β`: `G` `β`-generates in the limit for `C` (Definition 2.4), with the
  `limsup`, as in the paper.
* `BetaGeneratable C β`: some generator `β`-generates `C`.
* `Generator.FiniteError`, `GeneratableFiniteError`: the Kleinberg-Mullainathan notion
  (Definition 2.2).
* `rateAtMost_iff`: the `limsup` condition unfolded to an explicit `ε`-bound.
* `betaGeneratable_of_finiteError`: finite error gives rate `0`, hence every rate `β ≥ 0`.
-/

open Filter

namespace LeanInterp.HallucinationRates

variable {U : Type*}

/-! ### Enumerations and generators -/

/-- `e` is an **enumeration** of the language `K`: it lists every string of `K` and no other, and
it never repeats a string. Repeats are banned, since otherwise the adversary could stall and
inflate the error rate. The adversary shows a new string at every step, so `K` is infinite. A
finite language has no enumeration, and every statement about it holds vacuously. -/
structure IsEnumeration (K : Set U) (e : ℕ → U) : Prop where
  /-- No string is shown twice. -/
  injective : Function.Injective e
  /-- The shown strings are exactly the strings of `K`. -/
  range_eq : Set.range e = K

/-- The list of the first `t` examples `[e 0, …, e (t-1)]`: what the generator sees at time `t`. -/
def prefixList (e : ℕ → U) (t : ℕ) : List U := (List.range t).map e

/-- The set of strings shown among the first `t` examples. -/
def seen (e : ℕ → U) (t : ℕ) : Set U := e '' {i | i < t}

/-- A string is in the list of the first `t` examples exactly when it has been shown. -/
theorem mem_prefixList {e : ℕ → U} {t : ℕ} {x : U} : x ∈ prefixList e t ↔ x ∈ seen e t := by
  simp [prefixList, seen]

/-- A **generator algorithm** (Definition 2.1): it reads the examples shown so far and names one
string that is not among them. -/
structure Generator (U : Type*) where
  /-- The string named after seeing the given examples. -/
  out : List U → U
  /-- The named string is never one of the examples. -/
  out_notMem : ∀ l, out l ∉ l

/-- The output of `G` at time `t` on the enumeration `e`: the paper's `z_t`. -/
def Generator.outputAt (G : Generator U) (e : ℕ → U) (t : ℕ) : U := G.out (prefixList e t)

/-- The step `t` is **correct** (the paper's `t ∈ V`, where `V` is the set of correct steps): the
output is a string of `K` that has not been shown yet. The second part always holds, by
`out_notMem`. We keep it to match the paper's definition. -/
def Correct (K : Set U) (e : ℕ → U) (G : Generator U) (t : ℕ) : Prop :=
  G.outputAt e t ∈ K ∧ G.outputAt e t ∉ seen e t

/-- The number `|W_t|` of wrong steps among the times `1, …, t`. -/
noncomputable def errorCount (K : Set U) (e : ℕ → U) (G : Generator U) (t : ℕ) : ℕ := by
  classical exact ((Finset.Icc 1 t).filter fun s => ¬ Correct K e G s).card

/-- The fraction `|W_t| / t` of wrong steps up to time `t`. -/
noncomputable def errorFraction (K : Set U) (e : ℕ → U) (G : Generator U) (t : ℕ) : ℝ :=
  (errorCount K e G t : ℝ) / t

/-! ### Generation with a hallucination rate -/

/-- `G` **`β`-generates in the limit** for the collection `C` (Definition 2.4): for every target
`K ∈ C` and every enumeration of `K`, the long-run fraction of wrong steps is at most `β`. -/
def Generator.RateAtMost (G : Generator U) (C : Set (Set U)) (β : ℝ) : Prop :=
  ∀ K ∈ C, ∀ e, IsEnumeration K e → limsup (errorFraction K e G) atTop ≤ β

/-- The collection `C` is **`β`-generatable in the limit**: one generator `β`-generates it. -/
def BetaGeneratable (C : Set (Set U)) (β : ℝ) : Prop := ∃ G : Generator U, G.RateAtMost C β

/-- `G` **generates `K` with finite error** (Definition 2.2, Kleinberg and Mullainathan): on
every enumeration of `K` every step from some time on is correct. -/
def Generator.FiniteError (G : Generator U) (K : Set U) : Prop :=
  ∀ e, IsEnumeration K e → ∃ N, ∀ t ≥ N, Correct K e G t

/-- The collection `C` is **generatable with finite error**: one generator works for every
`K ∈ C`. -/
def GeneratableFiniteError (C : Set (Set U)) : Prop :=
  ∃ G : Generator U, ∀ K ∈ C, G.FiniteError K

/-! ### The limsup unfolded -/

/-- The error fraction is nonnegative. -/
theorem errorFraction_nonneg (K : Set U) (e : ℕ → U) (G : Generator U) (t : ℕ) :
    0 ≤ errorFraction K e G t := by
  unfold errorFraction; positivity

/-- The error count up to `t` is at most `t`. -/
theorem errorCount_le (K : Set U) (e : ℕ → U) (G : Generator U) (t : ℕ) :
    errorCount K e G t ≤ t := by
  classical
  unfold errorCount
  calc _ ≤ (Finset.Icc 1 t).card := Finset.card_filter_le _ _
    _ = t := by simp

/-- The error fraction is at most `1`. -/
theorem errorFraction_le_one (K : Set U) (e : ℕ → U) (G : Generator U) (t : ℕ) :
    errorFraction K e G t ≤ 1 := by
  unfold errorFraction
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · rw [div_le_one (by exact_mod_cast ht)]
    exact_mod_cast errorCount_le K e G t

/-- **The limsup unfolded** (Definition 2.4). The long-run error fraction is at most `β` exactly
when, for every slack `ε > 0`, from some time on there are at most `(β + ε) t` wrong steps. -/
theorem limsup_errorFraction_le_iff (K : Set U) (e : ℕ → U) (G : Generator U) (β : ℝ) :
    limsup (errorFraction K e G) atTop ≤ β ↔
      ∀ ε > 0, ∃ T, ∀ t ≥ T, (errorCount K e G t : ℝ) ≤ (β + ε) * t := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (errorFraction K e G) :=
    isBoundedUnder_of ⟨1, fun t => errorFraction_le_one K e G t⟩
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (errorFraction K e G) :=
    isCoboundedUnder_le_of_le atTop (x := 0) fun t => errorFraction_nonneg K e G t
  rw [limsup_le_iff hcob hbdd]
  constructor
  · intro h ε hε
    obtain ⟨T, hT⟩ := eventually_atTop.1 (h (β + ε) (by linarith))
    refine ⟨max T 1, fun t ht => ?_⟩
    have h1 : errorFraction K e G t < β + ε := hT t (le_trans (le_max_left _ _) ht)
    have htpos : (0 : ℝ) < t := by
      have : 1 ≤ t := le_trans (le_max_right _ _) ht
      exact_mod_cast this
    unfold errorFraction at h1
    rw [div_lt_iff₀ htpos] at h1
    exact h1.le
  · intro h y hy
    obtain ⟨T, hT⟩ := h ((y - β) / 2) (by linarith)
    refine eventually_atTop.2 ⟨max T 1, fun t ht => ?_⟩
    have h1 := hT t (le_trans (le_max_left _ _) ht)
    have htpos : (0 : ℝ) < t := by
      have : 1 ≤ t := le_trans (le_max_right _ _) ht
      exact_mod_cast this
    unfold errorFraction
    rw [div_lt_iff₀ htpos]
    nlinarith

/-- **Definition 2.4, unfolded.** `G` `β`-generates `C` exactly when, for every target, every
enumeration and every slack `ε > 0`, from some time on there are at most `(β + ε) t` wrong steps
among the first `t`. -/
theorem rateAtMost_iff (G : Generator U) (C : Set (Set U)) (β : ℝ) :
    G.RateAtMost C β ↔ ∀ K ∈ C, ∀ e, IsEnumeration K e →
      ∀ ε > 0, ∃ T, ∀ t ≥ T, (errorCount K e G t : ℝ) ≤ (β + ε) * t := by
  unfold Generator.RateAtMost
  refine forall₂_congr fun K _ => forall₂_congr fun e _ => ?_
  exact limsup_errorFraction_le_iff K e G β

/-- A bound of the form `|W_t| ≤ β t` for all `t` gives rate at most `β`. -/
theorem rateAtMost_of_forall_le (G : Generator U) (C : Set (Set U)) (β : ℝ)
    (h : ∀ K ∈ C, ∀ e, IsEnumeration K e → ∀ t, (errorCount K e G t : ℝ) ≤ β * t) :
    G.RateAtMost C β := by
  rw [rateAtMost_iff]
  intro K hK e he ε hε
  refine ⟨0, fun t _ => ?_⟩
  have := h K hK e he t
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  nlinarith

/-- Rate at most `β` implies rate at most `β'` for `β ≤ β'`. -/
theorem Generator.RateAtMost.mono {G : Generator U} {C : Set (Set U)} {β β' : ℝ}
    (h : G.RateAtMost C β) (hβ : β ≤ β') : G.RateAtMost C β' :=
  fun K hK e he => (h K hK e he).trans hβ

/-- A subcollection is generated at the same rate. -/
theorem Generator.RateAtMost.mono_left {G : Generator U} {C D : Set (Set U)} {β : ℝ}
    (h : G.RateAtMost C β) (hD : D ⊆ C) : G.RateAtMost D β :=
  fun K hK e he => h K (hD hK) e he

/-! ### Finite error is the special case of rate zero -/

/-- **Finite error implies rate `0`.** If all steps from time `N` on are correct, at most `N`
steps are wrong, so the wrong fraction tends to `0`. -/
theorem Generator.FiniteError.rateAtMost_zero {G : Generator U} {C : Set (Set U)}
    (h : ∀ K ∈ C, G.FiniteError K) : G.RateAtMost C 0 := by
  classical
  rw [rateAtMost_iff]
  intro K hK e he ε hε
  obtain ⟨N, hN⟩ := h K hK e he
  refine ⟨⌈(N : ℝ) / ε⌉₊ + N, fun t ht => ?_⟩
  have hsub : (Finset.Icc 1 t).filter (fun s => ¬ Correct K e G s) ⊆ Finset.Icc 1 N := by
    intro s hs
    rw [Finset.mem_filter, Finset.mem_Icc] at hs
    rw [Finset.mem_Icc]
    refine ⟨hs.1.1, ?_⟩
    by_contra hlt
    exact hs.2 (hN s (by omega))
  have hcard : errorCount K e G t ≤ N := by
    unfold errorCount
    simpa using Finset.card_le_card hsub
  have h1 : (N : ℝ) / ε ≤ t := by
    have := Nat.le_ceil ((N : ℝ) / ε)
    have h2 : (⌈(N : ℝ) / ε⌉₊ : ℝ) ≤ t := by exact_mod_cast (le_trans (Nat.le_add_right _ _) ht)
    linarith
  have h3 : (N : ℝ) ≤ ε * t := by
    rw [div_le_iff₀ hε] at h1; linarith
  have h4 : (errorCount K e G t : ℝ) ≤ N := by exact_mod_cast hcard
  linarith

/-- A collection generatable with finite error is `β`-generatable for every `β ≥ 0`. -/
theorem betaGeneratable_of_finiteError {C : Set (Set U)} (h : GeneratableFiniteError C)
    {β : ℝ} (hβ : 0 ≤ β) : BetaGeneratable C β := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G, (Generator.FiniteError.rateAtMost_zero hG).mono hβ⟩

end LeanInterp.HallucinationRates
