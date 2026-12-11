import LeanInterp.Identifiability.XorInterpretations

/-!
# Definition 3 as printed admits almost no interpretation (Méloux et al., Definition 3)

Definition 3 asks a square to commute on all of `ℝ^{|V_{PA_j}|}`: reading the parents' activations
and applying the gate must give the same bit as running the neuron and reading its activation.
The paper's interpretation search checks this only on the activations the data produce
(Section 3). This file shows that the difference matters.

**The result.** Take a single neuron that applies any activation `σ` to `∑ w_i h_i + c`, where at
least two parents have nonzero weights. Read it, and each parent, as a bit through any maps.
If the square commutes for every activation vector, then the neuron's bit is the same for every
pre-activation (`literal_consistency_forces_constant`). The gate can never depend on the input.

**The idea.** Let `F z` be the neuron's bit at pre-activation `z + c`, and `ψ u = F (w_q u)`.
Put the activation `u` on the parent `q` and a second activation on the parent `p`, and set every
other parent to `0`. Moving `p` shifts the pre-activation by any amount. So every translate
`u ↦ ψ (u + t)` of `ψ` arises this way. Commutation says that each such translate is the gate
applied to fixed bits of the other parents and to the bit of `u`. There are finitely many such
functions, one per pattern of the other parents' bits. A function on `ℝ` with finitely many
translates is constant (`const_of_finite_translates`). By pigeonhole, some multiple `k t` with
`1 ≤ k ≤ n` of every `t` is a period. Then `t = (n! / k) · (k t / n!)` is a period too.

**The consequence for XOR.** The output neuron of `xorNet` is linear and reads `g'` and `k'` with
weights `1` and `-2`. Under the printed Definition 3 its read-out would be constant on all of `ℝ`,
which Definition 2 forbids. So no mapping of the full circuit is consistent in the printed sense
(`xorNet_not_consistentEverywhere`). The theorem asks for single-neuron groups and for an arrow
`NN` that computes `y` as `g' - 2 k'`. Under the paper's working definition on the data, two
interpretations are consistent (`orInterpretation_not_consistentEverywhere`).

## Main declarations

* `const_of_finite_translates`: a function on `ℝ` with finitely many translates is constant.
* `literal_consistency_forces_constant`: Definition 3 as printed forces a constant read-out.
* `xorNet_not_consistentEverywhere`: no mapping of the XOR network's full circuit with
  single-neuron groups is consistent in the printed sense.
* `literal_consistency_one_weight`, `copy_consistent`: with one nonzero weight the printed
  square can hold.
* `orInterpretation_not_consistentEverywhere`: the paper's interpretation is consistent on the
  data and not in the printed sense.
-/

namespace Identifiability

section Translates

variable {β : Type*}

/-- `t` is a **period** of `ψ` when shifting by `t` changes nothing. -/
def IsPeriod (ψ : ℝ → β) (t : ℝ) : Prop := ∀ u, ψ (u + t) = ψ u

/-- Periods add. -/
theorem IsPeriod.add {ψ : ℝ → β} {s t : ℝ} (hs : IsPeriod ψ s) (ht : IsPeriod ψ t) :
    IsPeriod ψ (s + t) := fun u ↦ by rw [← add_assoc, ht, hs]

/-- A natural multiple of a period is a period. -/
theorem IsPeriod.natMul {ψ : ℝ → β} {t : ℝ} (ht : IsPeriod ψ t) (m : ℕ) :
    IsPeriod ψ (m * t) := by
  induction m with
  | zero => intro u; simp
  | succ m ih =>
    have := ih.add ht
    rwa [← add_one_mul (m : ℝ) t, ← Nat.cast_succ] at this

/-- If two translates of `ψ`, by `i t` and `j t`, coincide, then `(j - i) t` is a period. -/
theorem isPeriod_of_translate_eq {ψ : ℝ → β} {t : ℝ} {i j : ℕ} (hij : i < j)
    (h : (fun u ↦ ψ (u + i * t)) = fun u ↦ ψ (u + j * t)) : IsPeriod ψ ((j - i : ℕ) * t) := by
  intro u
  have := congrFun h (u - i * t)
  simp only [sub_add_cancel] at this
  rw [this, Nat.cast_sub hij.le]
  ring_nf

/-- **Finitely many translates force a constant.** If every translate `u ↦ ψ (u + t)` of
`ψ : ℝ → β` lies in a finite set `S`, then `ψ` is constant. -/
theorem const_of_finite_translates (ψ : ℝ → β) {S : Set (ℝ → β)} (hS : S.Finite)
    (h : ∀ t, (fun u ↦ ψ (u + t)) ∈ S) (u v : ℝ) : ψ u = ψ v := by
  classical
  set n := hS.toFinset.card
  -- for every `t`, some multiple `k t` with `1 ≤ k ≤ n` is a period
  have hmul : ∀ t, ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ IsPeriod ψ (k * t) := by
    intro t
    have hmaps : ∀ i ∈ Finset.range (n + 1), (fun u ↦ ψ (u + i * t)) ∈ hS.toFinset :=
      fun i _ ↦ hS.mem_toFinset.2 (h _)
    obtain ⟨i, hi, j, hj, hne, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp [n]) hmaps
    simp only [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨j - i, by omega, by omega, isPeriod_of_translate_eq hlt heq⟩
    · exact ⟨i - j, by omega, by omega, isPeriod_of_translate_eq hlt heq.symm⟩
  -- every `t` is a period: `t = (n! / k) · (k · t / n!)`
  have hall : ∀ t, IsPeriod ψ t := by
    intro t
    obtain ⟨k, hk1, hkn, hk⟩ := hmul (t / n.factorial)
    have hdvd : k ∣ n.factorial := Nat.dvd_factorial hk1 hkn
    have := hk.natMul (n.factorial / k)
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have heq : ((n.factorial / k : ℕ) : ℝ) * (k * (t / n.factorial)) = t := by
      rw [Nat.cast_div hdvd hk0]
      field_simp
    rwa [heq] at this
  have := hall (v - u) u
  rw [add_sub_cancel] at this
  exact this.symm

end Translates

/-! ## Definition 3 as printed, for one neuron -/

/-- A vector with the value `a` at `p`, the value `u` at `q`, and `0` elsewhere. -/
def twoPoint {P : Type*} [DecidableEq P] (p q : P) (a u : ℝ) : P → ℝ :=
  fun i ↦ if i = q then u else if i = p then a else 0

/-- The weighted sum of a two-point vector has two terms. -/
theorem sum_twoPoint {P : Type*} [Fintype P] [DecidableEq P] (w : P → ℝ) {p q : P} (hpq : p ≠ q)
    (a u : ℝ) : ∑ i, w i * twoPoint p q a u i = w p * a + w q * u := by
  rw [Fintype.sum_eq_add p q hpq]
  · simp [twoPoint, hpq]
  · intro i hi
    simp [twoPoint, hi.1, hi.2]

/-- **Definition 3 as printed forces a constant read-out.** A neuron applies `σ` to
`∑_i w_i h_i + c` over its parents `P`. The parents' activations are read as bits by `S`, the
neuron's by `τ`, and `gate` is the high-level gate. Suppose the square commutes for every
activation vector `h` of the parents, as Definition 3 states. If two different parents `p` and `q`
have nonzero weights, then `τ (σ (z + c))` does not depend on `z`: the neuron reads the same bit
whatever its input. -/
theorem literal_consistency_forces_constant {P : Type*} [Fintype P] (w : P → ℝ)
    (c : ℝ) (σ : ℝ → ℝ) (τ : ℝ → Bool) (S : P → ℝ → Bool) (gate : (P → Bool) → Bool) {p q : P}
    (hpq : p ≠ q) (hp : w p ≠ 0) (hq : w q ≠ 0)
    (h : ∀ x : P → ℝ, τ (σ (∑ i, w i * x i + c)) = gate fun i ↦ S i (x i)) (z z' : ℝ) :
    τ (σ (z + c)) = τ (σ (z' + c)) := by
  classical
  set F : ℝ → Bool := fun z ↦ τ (σ (z + c))
  set ψ : ℝ → Bool := fun u ↦ F (w q * u)
  -- each translate of `ψ` is the gate with all bits but `q`'s fixed
  have htrans : ∀ t, (fun u ↦ ψ (u + t)) ∈
      Set.range fun b : P → Bool ↦ fun u ↦ gate (Function.update b q (S q u)) := by
    intro t
    -- the activation of `p` that absorbs the shift `t`
    set a := w q * t / w p
    refine ⟨fun i ↦ S i (twoPoint p q a 0 i), funext fun u ↦ ?_⟩
    have hx := h (twoPoint p q a u)
    rw [sum_twoPoint w hpq] at hx
    have hsum : w p * a + w q * u = w q * (u + t) := by simp only [a]; field_simp; ring
    have hbits : Function.update (fun i ↦ S i (twoPoint p q a 0 i)) q (S q u) =
        fun i ↦ S i (twoPoint p q a u i) := by
      funext i
      by_cases hi : i = q
      · subst hi; simp [twoPoint]
      · simp [twoPoint, hi]
    simp only [ψ, F]
    rw [hbits, ← hx, hsum]
  have hψ := const_of_finite_translates ψ (Set.finite_range _) htrans
  have hF : ∀ z, F z = ψ (z / w q) := fun z ↦ by simp only [ψ]; rw [mul_div_cancel₀ z hq]
  change F z = F z'
  rw [hF z, hF z', hψ]

/-- **Sanity check: the hypotheses can hold.** With two nonzero weights, a constant read-out and a
constant gate make the square commute everywhere. The theorem says that the read-out must be
constant on the values `σ` takes. -/
theorem constant_readout_consistent :
    ∀ x : Fin 2 → ℝ, (fun _ : ℝ ↦ true) (relu (∑ i, ![1, 1] i * x i + 0)) =
      (fun _ : Fin 2 → Bool ↦ true) fun i ↦ predict (x i) :=
  fun _ ↦ rfl

/-- **The two nonzero weights are needed.** With a single nonzero weight, the square commutes
everywhere for a read-out that is not constant: the neuron copies its parent `0` and both read
with the threshold `1/2`. -/
theorem literal_consistency_one_weight :
    (∀ x : Fin 2 → ℝ, predict (id (∑ i, ![1, 0] i * x i + 0)) =
      (fun bits : Fin 2 → Bool ↦ bits 0) fun i ↦ predict (x i)) ∧
    predict (id (0 + 0)) ≠ predict (id (1 + 0)) := by
  refine ⟨fun x ↦ by simp [Fin.sum_univ_two], by norm_num [predict]⟩

/-- A two-neuron network as a mapping: the neuron `false` is the input, the neuron `true` copies
it, and each variable reads its own neuron with the threshold `1/2`. -/
noncomputable def copyMapping : Mapping Bool Bool fun _ ↦ Bool where
  group j := {j}
  read j f := predict (f ⟨j, rfl⟩)
  read_surjective j b := by
    cases b
    · exact ⟨fun _ ↦ 0, by norm_num [predict]⟩
    · exact ⟨fun _ ↦ 1, by norm_num [predict]⟩

/-- The copy algorithm: the variable `true` has the parent `false` and copies it. -/
def copyAlgorithm : GateAlgorithm Bool fun _ ↦ Bool where
  parents j := if j then {false} else ∅
  gate j v := if j then v false else false
  gate_local j a b h := by
    cases j
    · rfl
    · exact h false (by simp)

/-- **Sanity check of `ConsistentEverywhere.consistentOn`.** The copy neuron is consistent in the
printed sense of Definition 3, with surjective read-outs. So it is consistent on the states where
the output neuron copies the input neuron. -/
theorem copy_consistent :
    ConsistentEverywhere copyAlgorithm copyMapping (fun _ h _ ↦ h false) ∧
      ConsistentOn copyAlgorithm copyMapping {h | h true = h false} := by
  have hc : ConsistentEverywhere copyAlgorithm copyMapping (fun _ h _ ↦ h false) := by
    intro j hj h
    cases j
    · simp [copyAlgorithm] at hj
    · simp [copyAlgorithm, copyMapping, Mapping.value]
  refine ⟨hc, hc.consistentOn ?_⟩
  rintro h hh j -
  funext ⟨n, hn⟩
  simp only [copyMapping, Set.mem_singleton_iff] at hn
  subst hn
  cases n
  · rfl
  · exact hh

/-! ## The XOR network -/

/-- **No mapping of the XOR network is consistent in the printed sense.** Take any gates on the full
circuit's variables and any mapping (Definition 2) that reads each variable on its own neuron.
Let the arrow `NN` of Definition 3 compute the output as `y = g' - 2 k'`, as the network does
(`hnn`). Then the square of Definition 3 does not commute for every activation vector. At the
output it would force the read-out of `y` to be constant on all of `ℝ`, and Definition 2 asks it
to be surjective. -/
theorem xorNet_not_consistentEverywhere (A : GateAlgorithm XorUnit fun _ ↦ Bool)
    (hpar : A.parents = XorUnit.parents) (τ : Mapping Neuron XorUnit fun _ ↦ Bool)
    (hgroup : ∀ u, τ.group u = {u.neuron}) (nn : ∀ j, (Neuron → ℝ) → (τ.group j → ℝ))
    (hnn : ∀ h, nn .y h = fun _ ↦ h (2, 0) + -2 * h (2, 1)) :
    ¬ ConsistentEverywhere A τ nn := by
  classical
  intro hc
  -- a function on a singleton group is the constant at the group's neuron
  have hconstfun : ∀ (u : XorUnit) (f : τ.group u → ℝ),
      f = fun _ ↦ f ⟨u.neuron, by simp [hgroup u]⟩ := by
    intro u f
    funext n
    have hn : (n : Neuron) = u.neuron := by simpa [hgroup u] using n.property
    congr 1
    exact Subtype.ext hn
  -- read a single neuron's value through `τ`
  have hread : ∀ (u : XorUnit) (r : ℝ) (h : Neuron → ℝ), h u.neuron = r →
      τ.value u h = τ.read u fun _ ↦ r := by
    intro u r h hr
    simp only [Mapping.value]
    rw [hconstfun u (fun n ↦ h n)]
    simp [hr]
  -- the two-parent form of the commuting square at `y`
  let τy : ℝ → Bool := fun r ↦ τ.read .y fun _ ↦ r
  let S2 : Fin 2 → ℝ → Bool := ![fun r ↦ τ.read .g' fun _ ↦ r, fun r ↦ τ.read .k' fun _ ↦ r]
  let gate2 : (Fin 2 → Bool) → Bool := fun bits ↦ A.gate .y fun v ↦
    if v = .g' then bits 0 else if v = .k' then bits 1 else false
  have hsquare : ∀ x : Fin 2 → ℝ, τy (id (∑ i, ![1, -2] i * x i + 0)) =
      gate2 fun i ↦ S2 i (x i) := by
    intro x
    set h : Neuron → ℝ := fun n ↦ if n = (2, 0) then x 0 else if n = (2, 1) then x 1 else 0
    have hy := hc .y (by rw [hpar]; exact ⟨.g', by simp [XorUnit.parents]⟩) h
    rw [hnn] at hy
    simp only [Fin.sum_univ_two, id, add_zero]
    have hlhs : (h (2, 0) + -2 * h (2, 1)) = ![(1 : ℝ), -2] 0 * x 0 + ![(1 : ℝ), -2] 1 * x 1 := by
      simp [h]
    simp only [τy, gate2]
    rw [← hlhs, hy]
    apply A.gate_local
    intro v hv
    rw [hpar] at hv
    simp only [XorUnit.parents, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · simp [hread .g' (x 0) h (by simp [h, XorUnit.neuron]), S2]
    · simp [hread .k' (x 1) h (by simp [h, XorUnit.neuron]), S2]
  have hconst := literal_consistency_forces_constant ![1, -2] 0 id τy S2 gate2 (p := 0) (q := 1)
    (by decide) (by norm_num) (by norm_num) hsquare
  -- but the read-out of `y` is surjective
  obtain ⟨f₁, hf₁⟩ := τ.read_surjective .y true
  obtain ⟨f₀, hf₀⟩ := τ.read_surjective .y false
  rw [hconstfun .y f₁] at hf₁
  rw [hconstfun .y f₀] at hf₀
  have := hconst (f₁ ⟨XorUnit.y.neuron, by simp [hgroup]⟩) (f₀ ⟨XorUnit.y.neuron, by simp [hgroup]⟩)
  simp only [τy, id, add_zero] at this
  rw [hf₁, hf₀] at this
  exact absurd this (by decide)

/-- The arrow `NN` of Definition 3 for the XOR network: each neuron's layer formula applied to the
activations `h` of the previous layer. -/
noncomputable def xorNN : ∀ j, (Neuron → ℝ) → (thresholdMapping.group j → ℝ)
  | .a => fun h _ ↦ h (0, 0)
  | .b => fun h _ ↦ h (0, 1)
  | .g => fun h _ ↦ relu (h (0, 0) + h (0, 1))
  | .k => fun h _ ↦ relu (h (0, 0) + h (0, 1) + -1)
  | .g' => fun h _ ↦ relu (h (1, 0) + -1 * h (1, 1))
  | .k' => fun h _ ↦ relu (h (1, 1))
  | .y => fun h _ ↦ h (2, 0) + -2 * h (2, 1)

/-- **Sanity check: the hypotheses hold for the paper's own interpretation.** The interpretation
`orInterpretation` of `XorInterpretations.lean` has the circuit's parents and single-neuron
groups, and `xorNN` computes `y` as `g' - 2 k'`. The interpretation is consistent on the data
(`xorGates_isInterpretation`), and it is not consistent in the printed sense. -/
theorem orInterpretation_not_consistentEverywhere :
    xorNet.IsInterpretation fullCircuit xorData XorUnit.neuron orInterpretation thresholdMapping ∧
      ¬ ConsistentEverywhere orInterpretation thresholdMapping xorNN :=
  ⟨xorGates_isInterpretation rfl rfl rfl,
    xorNet_not_consistentEverywhere _ rfl _ (fun _ ↦ rfl) xorNN fun _ ↦ rfl⟩

end Identifiability
