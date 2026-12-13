import LeanInterp.WhichCircuit.Net

/-!
# Every finite domain has a larger one (post 2, finding E)

Post 2 observes that observational tests depend on the domain: "No matter how far we expand the
domain, there's always a larger one." We prove a weak form for ReLU networks. For every finite set
of inputs `D` there is a one-hidden-layer ReLU network with two subcircuits that both match the full
network everywhere on `D`, and that output different bits at a point outside `D`. So no finite
observational test separates every pair of subcircuits of every network.

The construction uses the bound `M = ∑_{x ∈ D} |x i₀|` on one input coordinate. The two hidden
neurons are `relu(x i₀ − M)` and `relu(−x i₀ − M)`. Both are `0` on `D`. At the point with
coordinate `M + 1` the first is `1` and the second is `0`.

**What the theorem does not say.** The network is built after `D`, and every hidden neuron is dead
on `D`. The full network and both subcircuits output the logit `0` at every point of `D`. So the
theorem says nothing about whether the circuit of a fixed network with live neurons is unique. A
stronger statement would fix a network with live neurons and a nonzero margin on `D`, and find an
extension of `D` that separates two of its subcircuits. We do not prove it.

## Main declarations

* `boundNet`, `leftVariant`, `rightVariant`: the network and its two subcircuits.
* `exists_subcircuits_agree_on_differ_off`: the theorem.
-/

namespace WhichCircuit

variable {ι : Type*}

/-- The network for a bound `M` on coordinate `i₀`: two hidden ReLU neurons computing
`relu(x i₀ − M)` and `relu(−x i₀ − M)`, both with output weight `1`, and output bias `0`. -/
noncomputable def boundNet [DecidableEq ι] (i₀ : ι) (M : ℝ) : OneHiddenNet ι (Fin 2) where
  inWeight n i := if i = i₀ then (if n = 0 then 1 else -1) else 0
  inBias _ := -M
  outWeight _ := 1
  outBias := 0
  act := relu

/-- The subcircuit that keeps only hidden neuron `n`, with all of its edges. Its edges from inputs
other than `i₀` carry weight `0`, and they keep every input connected, as a valid edge mask
requires. -/
def singleVariant (n : Fin 2) : Subcircuit ι (Fin 2) where
  nodes := {n}
  edges := ⟨fun m _ => decide (m = n), fun m => decide (m = n)⟩

/-- The subcircuit keeping the neuron `relu(x i₀ − M)`. -/
def leftVariant : Subcircuit ι (Fin 2) := singleVariant 0

/-- The subcircuit keeping the neuron `relu(−x i₀ − M)`. -/
def rightVariant : Subcircuit ι (Fin 2) := singleVariant 1

/-- A single-neuron subcircuit has a valid edge mask, provided there is at least one input. -/
theorem singleVariant_valid (i₀ : ι) (n : Fin 2) :
    (singleVariant (ι := ι) n).edges.IsValidFor (singleVariant (ι := ι) n).nodes := by
  refine ⟨⟨n, Finset.mem_singleton_self n⟩, ?_, ?_, ?_, ?_⟩
  · intro m i h; simpa [singleVariant] using h
  · intro m; simp [singleVariant]
  · intro m _; exact ⟨i₀, by simp_all [singleVariant]⟩
  · intro i; exact ⟨n, by simp [singleVariant]⟩

/-- The full network's logit: the sum of the two hidden neurons. -/
theorem boundNet_logit [Fintype ι] [DecidableEq ι] (i₀ : ι) (M : ℝ) (x : ι → ℝ) :
    (boundNet i₀ M).logit x = relu (-M + x i₀) + relu (-M + -x i₀) := by
  simp [boundNet, OneHiddenNet.logit, OneHiddenNet.readout, OneHiddenNet.hidden,
    Fin.sum_univ_two, ite_mul]

/-- The logit of the subcircuit keeping neuron `0`. -/
theorem leftVariant_logit [Fintype ι] [DecidableEq ι] (i₀ : ι) (M : ℝ) (x : ι → ℝ) :
    ((boundNet i₀ M).mask leftVariant.edges).logit x = relu (-M + x i₀) := by
  simp [boundNet, leftVariant, singleVariant, OneHiddenNet.mask, OneHiddenNet.logit,
    OneHiddenNet.readout, OneHiddenNet.hidden, ite_mul]

/-- The logit of the subcircuit keeping neuron `1`. -/
theorem rightVariant_logit [Fintype ι] [DecidableEq ι] (i₀ : ι) (M : ℝ) (x : ι → ℝ) :
    ((boundNet i₀ M).mask rightVariant.edges).logit x = relu (-M + -x i₀) := by
  simp [boundNet, rightVariant, singleVariant, OneHiddenNet.mask, OneHiddenNet.logit,
    OneHiddenNet.readout, OneHiddenNet.hidden, ite_mul]

/-- **For every finite domain there is a larger one.** Let `D` be any finite set of inputs in `ℝ^ι`,
with at least one coordinate `i₀`. There is a one-hidden-layer ReLU network with two subcircuits,
each with a valid edge mask, such that both subcircuits compute the full network's logit at every
input of `D`, and they output different bits at a point `p` outside `D`. The witness network depends
on `D`, and both of its neurons are dead on `D`: every logit there is `0`. -/
theorem exists_subcircuits_agree_on_differ_off [Fintype ι] (i₀ : ι) (D : Finset (ι → ℝ)) :
    ∃ (net : OneHiddenNet ι (Fin 2)) (sc₁ sc₂ : Subcircuit ι (Fin 2)) (p : ι → ℝ),
      net.act = relu ∧ sc₁.edges.IsValidFor sc₁.nodes ∧ sc₂.edges.IsValidFor sc₂.nodes ∧
      (∀ x ∈ D, (net.mask sc₁.edges).logit x = net.logit x ∧
        (net.mask sc₂.edges).logit x = net.logit x) ∧
      p ∉ D ∧ outBit ((net.mask sc₁.edges).logit p) ≠ outBit ((net.mask sc₂.edges).logit p) := by
  classical
  set M := ∑ x ∈ D, |x i₀| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun x _ => abs_nonneg _
  have hle : ∀ x ∈ D, |x i₀| ≤ M := fun x hx =>
    Finset.single_le_sum (f := fun y => |y i₀|) (fun y _ => abs_nonneg _) hx
  have hzero : ∀ x ∈ D, relu (-M + x i₀) = 0 ∧ relu (-M + -x i₀) = 0 := by
    intro x hx
    have := abs_le.mp (hle x hx)
    exact ⟨max_eq_right (by linarith), max_eq_right (by linarith)⟩
  set p : ι → ℝ := fun i => if i = i₀ then M + 1 else 0 with hp
  have hpi : p i₀ = M + 1 := by simp [hp]
  refine ⟨boundNet i₀ M, leftVariant, rightVariant, p, rfl, singleVariant_valid i₀ 0,
    singleVariant_valid i₀ 1, fun x hx => ?_, fun hpD => ?_, ?_⟩
  · simp only [leftVariant_logit, rightVariant_logit, boundNet_logit, (hzero x hx).1,
      (hzero x hx).2, add_zero, and_self]
  · have := hle p hpD
    rw [hpi, abs_of_nonneg (by linarith)] at this
    linarith
  · rw [leftVariant_logit, rightVariant_logit, hpi]
    have h₁ : relu (-M + (M + 1)) = 1 := by norm_num [relu]
    have h₂ : relu (-M + -(M + 1)) = 0 := max_eq_right (by linarith)
    rw [h₁, h₂]
    norm_num [outBit]

end WhichCircuit
