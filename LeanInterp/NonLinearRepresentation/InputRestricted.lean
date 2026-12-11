import Mathlib

/-!
# Input-restricted interventions (Sutter et al., Section 3.2 and Lemma 3)

Checking a causal abstraction against every possible intervention is hard in practice. Geiger et
al. (2024b), and Sutter et al. after them, only use **input-restricted interventions**: every
intervened value must itself be produced by the system on some input, possibly under another
input-restricted intervention. For example, `v_η ← f_A^{:η}(x')` sets node `η` to the value it
takes on the input `x'`, and `v_η ← f_A^{:η}(x', v_η' ← f_A^{:η'}(x''))` uses a value produced
under a further intervention.

We define this notion once for any system with intervened sites `ι`, values `W o` at site `o`, and
a run map `run x I o`: the value at site `o` on input `x` under intervention `I`. The algorithms
and the networks of the paper are both instances.

**Lemma 3** of the paper says that, with countably many inputs, there are only countably many
input-restricted interventions. We prove it here for any system with finitely many sites. The
proof sorts the interventions by the depth of the nesting that produces them; each depth is
countable by induction.

## Main declarations

* `InputRestricted`: the input-restricted interventions, as an inductive predicate.
* `InputRestricted.mono_values`: dropping or keeping values keeps an intervention input-restricted.
* `InputRestricted.countable`: Lemma 3.
-/

namespace NonLinearRepresentation

variable {X ι : Type} {W : ι → Type}

/-- **Input-restricted interventions** (Section 3.2, Appendix F.2). An intervention `I` fixes some
sites to values. It is input-restricted when every value it fixes is the value of that site on some
input `x'` under some input-restricted intervention `I'`. The intervention that fixes nothing is
input-restricted, which starts the recursion.

The constructor takes the sources as functions (`srcX` gives the input `x'` and `srcI` the
intervention `I'` behind each fixed value), so that Lean accepts the recursion. Use `of_sources`
to build an input-restricted intervention and `induct` to reason about all of them. -/
inductive InputRestricted (run : X → ((o : ι) → Option (W o)) → (o : ι) → W o) :
    ((o : ι) → Option (W o)) → Prop
  | intro (I : (o : ι) → Option (W o))
      (srcX : ∀ o c, I o = some c → X)
      (srcI : ∀ o c, I o = some c → (o' : ι) → Option (W o'))
      (hsrc : ∀ o c h, InputRestricted run (srcI o c h))
      (heq : ∀ o c h, run (srcX o c h) (srcI o c h) o = c) :
      InputRestricted run I

namespace InputRestricted

variable {run : X → ((o : ι) → Option (W o)) → (o : ι) → W o}

/-- An intervention is input-restricted when every value it fixes is produced on some input under
some input-restricted intervention. -/
theorem of_sources {I : (o : ι) → Option (W o)}
    (h : ∀ o c, I o = some c → ∃ x' I', InputRestricted run I' ∧ run x' I' o = c) :
    InputRestricted run I := by
  choose srcX srcI hsrc heq using h
  exact .intro I srcX srcI hsrc heq

/-- Every value fixed by an input-restricted intervention is produced by the system on some input
under some input-restricted intervention. -/
theorem source {I : (o : ι) → Option (W o)} (hI : InputRestricted run I) {o : ι} {c : W o}
    (h : I o = some c) : ∃ x' I', InputRestricted run I' ∧ run x' I' o = c := by
  cases hI with
  | intro _ srcX srcI hsrc heq => exact ⟨_, _, hsrc o c h, heq o c h⟩

/-- **Induction over input-restricted interventions.** To prove a property `P` of every
input-restricted intervention, prove it for `I` assuming it for the interventions behind the
values that `I` fixes. -/
theorem induct (P : ((o : ι) → Option (W o)) → Prop)
    (step : ∀ I, (∀ o c, I o = some c → ∃ x' I', InputRestricted run I' ∧ P I' ∧
      run x' I' o = c) → P I) {I : (o : ι) → Option (W o)} (hI : InputRestricted run I) : P I := by
  induction hI with
  | intro I srcX srcI hsrc heq ih =>
    exact step I fun o c h ↦ ⟨_, _, hsrc o c h, ih o c h, heq o c h⟩

/-- The intervention that fixes nothing is input-restricted. -/
theorem none : InputRestricted run fun _ ↦ Option.none :=
  of_sources fun _ _ h ↦ by cases h

/-- An intervention that fixes, on each site, either nothing or the value an input-restricted
intervention `I` fixes there, is input-restricted. For example, dropping some sites of an
input-restricted intervention keeps it input-restricted. -/
theorem mono_values {I J : (o : ι) → Option (W o)} (hI : InputRestricted run I)
    (h : ∀ o, J o = Option.none ∨ J o = I o) : InputRestricted run J := by
  refine of_sources fun o c hc ↦ ?_
  rcases h o with h' | h'
  · rw [h'] at hc; cases hc
  · exact hI.source (h' ▸ hc)

/-! ## Lemma 3: countably many input-restricted interventions -/

/-- The input-restricted interventions of nesting depth at most `n`. Depth `0` holds the empty
intervention. Depth `n + 1` holds the interventions whose values come from runs under interventions
of depth at most `n`. -/
def depth (run : X → ((o : ι) → Option (W o)) → (o : ι) → W o) :
    ℕ → Set ((o : ι) → Option (W o))
  | 0 => {fun _ ↦ Option.none}
  | n + 1 => {I | ∀ o c, I o = some c → ∃ x' I', I' ∈ depth run n ∧ run x' I' o = c}

/-- The depths are nested: an intervention of depth `n` also has depth `n + 1`. -/
theorem depth_mono_succ (n : ℕ) : depth run n ⊆ depth run (n + 1) := by
  induction n with
  | zero =>
    intro I hI o c hc
    rw [depth, Set.mem_singleton_iff] at hI
    subst hI
    cases hc
  | succ n ih =>
    intro I hI o c hc
    obtain ⟨x', I', hI', rfl⟩ := hI o c hc
    exact ⟨x', I', ih hI', rfl⟩

/-- The depths are nested: depth `m` is contained in depth `n` when `m ≤ n`. -/
theorem depth_mono {m n : ℕ} (h : m ≤ n) : depth run m ⊆ depth run n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (depth_mono_succ _)

/-- Every input-restricted intervention has some finite depth, because it fixes finitely many
sites and each fixed value comes from an intervention of smaller depth. -/
theorem exists_depth [Finite ι] {I : (o : ι) → Option (W o)} (hI : InputRestricted run I) :
    ∃ n, I ∈ depth run n := by
  have := Fintype.ofFinite ι
  refine induct (fun I ↦ ∃ n, I ∈ depth run n) (fun I ih ↦ ?_) hI
  -- each fixed site has a source of some depth; take the largest
  have hsite : ∀ o, ∃ n, ∀ c, I o = some c → ∃ x' I', I' ∈ depth run n ∧ run x' I' o = c := by
    intro o
    cases hIo : I o with
    | none => exact ⟨0, fun c hc ↦ by cases hc⟩
    | some c =>
      obtain ⟨x', I', -, ⟨n, hn⟩, hrun⟩ := ih o c hIo
      exact ⟨n, fun c' hc' ↦ ⟨x', I', hn, by cases hc'; exact hrun⟩⟩
  choose n hn using hsite
  refine ⟨Finset.univ.sup n + 1, fun o c hc ↦ ?_⟩
  obtain ⟨x', I', hI', hrun⟩ := hn o c hc
  exact ⟨x', I', depth_mono (Finset.le_sup (Finset.mem_univ o)) hI', hrun⟩

/-- Every intervention of finite depth is input-restricted. -/
theorem of_mem_depth {n : ℕ} {I : (o : ι) → Option (W o)} (h : I ∈ depth run n) :
    InputRestricted run I := by
  induction n generalizing I with
  | zero =>
    rw [depth, Set.mem_singleton_iff] at h
    subst h
    exact none
  | succ n ih =>
    refine of_sources fun o c hc ↦ ?_
    obtain ⟨x', I', hI', hrun⟩ := h o c hc
    exact ⟨x', I', ih hI', hrun⟩

/-- Each depth holds countably many interventions when there are countably many inputs and
finitely many sites: the values at depth `n + 1` come from countably many runs. -/
theorem countable_depth [Countable X] [Finite ι] (n : ℕ) : (depth run n).Countable := by
  induction n with
  | zero => exact Set.countable_singleton _
  | succ n ih =>
    -- the values that depth `n + 1` may put at site `o`
    let vals : (o : ι) → Set (Option (W o)) := fun o ↦
      insert Option.none (Set.range fun p : X × depth run n ↦ some (run p.1 p.2.val o))
    have hvals : ∀ o, (vals o).Countable := fun o ↦
      have := ih.to_subtype
      (Set.countable_range _).insert _
    refine (Set.countable_pi hvals).mono ?_
    intro I hI o
    cases hIo : I o with
    | none => exact Set.mem_insert _ _
    | some c =>
      obtain ⟨x', I', hI', hrun⟩ := hI o c hIo
      exact Set.mem_insert_of_mem _ ⟨(x', ⟨I', hI'⟩), by simp [hrun]⟩

/-- **Lemma 3.** With countably many inputs and finitely many intervened sites, the set of
input-restricted interventions is countable. -/
theorem countable [Countable X] [Finite ι] (run : X → ((o : ι) → Option (W o)) → (o : ι) → W o) :
    {I | InputRestricted run I}.Countable := by
  refine (Set.countable_iUnion fun n ↦ countable_depth (run := run) n).mono fun I hI ↦ ?_
  obtain ⟨n, hn⟩ := exists_depth hI
  exact Set.mem_iUnion.2 ⟨n, hn⟩

end InputRestricted

end NonLinearRepresentation
