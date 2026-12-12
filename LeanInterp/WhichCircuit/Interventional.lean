import LeanInterp.WhichCircuit.EdgeVariants

/-!
# Interventional faithfulness as a commuting square (post 3, finding F)

Post 3 asks that interpreting and intervening commute: "interpret then intervene" should equal
"intervene then interpret". To compare the two worlds we need a map from interventions on the full
model to interventions on the subcircuit. The canonical map intervenes "on the same node in both".
Interventional faithfulness on a set of inputs `D` then says: for every intervention `i`, the full
model under `i` and the subcircuit under the translated intervention give the same output bits
on `D`.

The code follows this square for in-circuit neurons. For an out-of-circuit neuron it intervenes
only on the full model and runs the subcircuit unchanged. Under zero-ablation of edges, a
subcircuit with a valid edge mask has no edge leaving an out-of-circuit neuron. Intervening on that
neuron does nothing to it, so the code's test is the commuting square after all. If the subcircuit
also matches the full model on `D`, the out-of-circuit test passes exactly when the full model is
invariant to the intervention.

## Main declarations

* `CommutesOn`: the commuting square on a set of inputs, for a translation map of interventions.
* `agreement_eq_one_iff`: a match rate is `1` exactly when the two functions agree on `D`.
* `inCircuitScore_eq_one_iff`: the in-circuit score is `1` iff the square commutes under the
  canonical map.
* `outCircuitScore_eq_inCircuitScore`: for a valid subcircuit and an out-of-circuit neuron, the
  code's out-of-circuit score equals the commuting-square score.
* `outCircuitScore_eq_one_iff_invariant`: for a perfect subcircuit, the out-of-circuit test passes
  iff the full model is invariant.
-/

namespace WhichCircuit

/-- **Interventional faithfulness as a commuting square.** `full i` is the full model's output
under intervention `i`, `sub j` the subcircuit's output under intervention `j`, and `τ` translates
interventions on the full model into interventions on the subcircuit. The square commutes on `D`
for the interventions in `Is` when both paths give the same output on every input of `D`. -/
def CommutesOn {ι κ X Y : Type*} (full : ι → X → Y) (sub : κ → X → Y) (τ : ι → κ)
    (Is : Set ι) (D : Finset X) : Prop :=
  ∀ i ∈ Is, ∀ x ∈ D, full i x = sub (τ i) x

/-- A match rate on a nonempty finite set is `1` exactly when the two functions agree on every
input of the set. -/
theorem agreement_eq_one_iff {X Y : Type*} [DecidableEq Y] {D : Finset X} (hD : D.Nonempty)
    (f g : X → Y) : agreement uniformWeight D f g = 1 ↔ ∀ x ∈ D, f x = g x := by
  classical
  have hcard : (0 : ℝ) < D.card := by exact_mod_cast hD.card_pos
  simp only [agreement, uniformWeight, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  rw [div_eq_one_iff_eq hcard.ne', Nat.cast_inj, Finset.card_filter_eq_iff]

variable {I N : Type*} [Fintype I] [Fintype N] [DecidableEq N]

/-- The full network's output bit under the intervention "add `a` to neuron `n`". -/
noncomputable def fullUnder (net : OneHiddenNet I N) (i : N × ℝ) (x : I → ℝ) : Bool :=
  outBit (net.intervene i.1 i.2 x)

/-- A subcircuit's output bit under the intervention "add `a` to neuron `n`". -/
noncomputable def subUnder (net : OneHiddenNet I N) (sc : Subcircuit I N) (i : N × ℝ)
    (x : I → ℝ) : Bool :=
  outBit ((net.mask sc.edges).intervene i.1 i.2 x)

/-- **The in-circuit test is the commuting square.** On a nonempty set of inputs, the in-circuit
score for adding `a` to `n` is `1` exactly when the square commutes for that intervention under
the canonical node-to-node map (the identity on neurons). -/
theorem inCircuitScore_eq_one_iff (net : OneHiddenNet I N) (sc : Subcircuit I N) (n : N)
    (a : ℝ) {D : Finset (I → ℝ)} (hD : D.Nonempty) :
    inCircuitScore net sc n a D = 1 ↔
      CommutesOn (fullUnder net) (subUnder net sc) id {(n, a)} D := by
  simp only [inCircuitScore, agreement_eq_one_iff hD, CommutesOn, Set.mem_singleton_iff,
    forall_eq, id, fullUnder, subUnder]

/-- **The code's out-of-circuit test is the commuting square.** For a valid edge mask and a neuron
outside the node mask, the subcircuit ignores the intervention. So comparing the intervened full
model with the unintervened subcircuit, as the code does, gives the same score as comparing it
with the intervened subcircuit. -/
theorem outCircuitScore_eq_inCircuitScore (net : OneHiddenNet I N) {sc : Subcircuit I N}
    (hv : sc.edges.IsValidFor sc.nodes) {n : N} (hn : n ∉ sc.nodes) (a : ℝ)
    (D : Finset (I → ℝ)) : outCircuitScore net sc n a D = inCircuitScore net sc n a D := by
  simp only [outCircuitScore, inCircuitScore, net.mask_intervene_of_not_mem hv hn]

/-- **For a perfect subcircuit, the out-of-circuit test passes iff the full model is invariant.**
If the subcircuit matches the full network's bits on a nonempty set `D`, then the out-of-circuit
score for adding `a` to `n` is `1` exactly when this intervention leaves the full network's bits
unchanged on `D`. -/
theorem outCircuitScore_eq_one_iff_invariant (net : OneHiddenNet I N) (sc : Subcircuit I N)
    (n : N) (a : ℝ) {D : Finset (I → ℝ)} (hD : D.Nonempty)
    (hperf : ∀ x ∈ D, outBit ((net.mask sc.edges).logit x) = outBit (net.logit x)) :
    outCircuitScore net sc n a D = 1 ↔
      ∀ x ∈ D, outBit (net.intervene n a x) = outBit (net.logit x) := by
  rw [outCircuitScore, agreement_eq_one_iff hD]
  exact forall₂_congr fun x hx => by rw [hperf x hx]

/-- The hypotheses of `outCircuitScore_eq_inCircuitScore` and
`outCircuitScore_eq_one_iff_invariant` hold in a non-degenerate case: the all-edges variant of the
XOR network is valid and perfect on the four canonical inputs, and `h₂` is out of its circuit.
The full network is invariant to any value added to `h₂`, and the out-of-circuit score is `1`. -/
theorem outCircuit_sanity (a : ℝ) :
    allVariant.edges.IsValidFor allVariant.nodes ∧ (2 : Fin 3) ∉ allVariant.nodes ∧
      canonicalInputs.Nonempty ∧
      (∀ x ∈ canonicalInputs,
        outBit ((xorNet.mask allVariant.edges).logit x) = outBit (xorNet.logit x)) ∧
      outCircuitScore xorNet allVariant 2 a canonicalInputs = 1 := by
  refine ⟨allEdges_valid, by decide, ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (true, true))⟩,
    fun x _ => by rw [allVariant_logit], (edgeVariants_outCircuit a).1⟩

end WhichCircuit
