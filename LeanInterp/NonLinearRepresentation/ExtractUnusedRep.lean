import Mathlib

/-!
# The procedure `extract_unused_rep` can loop forever (Sutter et al., Figure 7)

The proof of Theorem 1 first defines the alignment map `ϕ_ℓ` on a countable set `D` of activations.
It then extends `ϕ_ℓ` to a bijection of `ℝ^{|ψ_ℓ|}` (Equation 34). Points outside `D ∪ ϕ_ℓ(D)`
are fixed. A point `h` of `ϕ_ℓ(D) \ D` is sent to `extract_unused_rep(h)` (Figure 7):

```
rep = h
while rep ∈ ϕ_ℓ(D): rep = ϕ_ℓ⁻¹(rep)
return rep
```

The loop walks backwards along `ϕ_ℓ`. It stops only if the backward chain leaves `ϕ_ℓ(D)`. We give
a countable `D ⊆ ℝ`, an injective `ϕ`, and a start point in `ϕ(D) \ D` from which the backward chain
never leaves `ϕ(D)`: `D = {1, 2, 3, …}`, `ϕ(n) = n - 1`, start at `0`. The loop visits
`0, 1, 2, 3, …`.

The Lean theorem covers only `ℝ`, a layer of width 1. Assumption 4 (`MatchableOrdering`) puts each
algorithm node in its own neuron and keeps a spare neuron in every hidden layer. So a layer that
holds a node has width at least 2. We lift the example to `ℝ^d` along the diagonal. For `d = 2`,
take `D = {(n, n) | n ≥ 1}`, `ϕ(n, n) = (n - 1, n - 1)` and start at `(0, 0)`. This map is
injective on each coordinate, as the paper's Definition 8 asks of `ϕ`. We do not formalize this
lift.

The extension the proof needs still exists: a bijection that agrees with an injective map on a
countable subset of an uncountable set always exists (`Cardinal.extend_function_of_lt`). Our proof
of Theorem 1 uses that result instead (`MatchableOrdering.phiC_spec`).

## Main declarations

* `BackwardChainDiverges`: the loop of Figure 7 never stops.
* `extractUnusedRep_diverges`: the example above.
-/

namespace NonLinearRepresentation

/-- The loop of Figure 7 started at `h` **never stops**: there is an infinite backward chain
`ϕ(s 0) = h`, `ϕ(s (n + 1)) = s n`. Since `ϕ` is injective, the chain is the run of the loop: the
`n`-th value of `rep` after `h` is `s n`, and it lies in `ϕ(D)`, so the loop goes on. -/
def BackwardChainDiverges {D : Set ℝ} (phi : D → ℝ) (h : ℝ) : Prop :=
  ∃ s : ℕ → D, phi (s 0) = h ∧ ∀ n, phi (s (n + 1)) = s n

/-- The domain `{1, 2, 3, …}` of the example. -/
def chainDomain : Set ℝ := {r | ∃ n : ℕ, r = n + 1}

/-- The map `ϕ(r) = r - 1` on `{1, 2, 3, …}`. -/
noncomputable def chainMap (r : chainDomain) : ℝ := r - 1

/-- **Figure 7 can loop forever.** The domain `{1, 2, 3, …}` is countable, `ϕ(r) = r - 1` is
injective, and `0` lies in `ϕ(D)` but not in `D`. Yet the loop started at `0` never stops. -/
theorem extractUnusedRep_diverges :
    chainDomain.Countable ∧ Function.Injective chainMap ∧ (0 : ℝ) ∈ Set.range chainMap ∧
      (0 : ℝ) ∉ chainDomain ∧ BackwardChainDiverges chainMap 0 := by
  have hmem : ∀ n : ℕ, ((n : ℝ) + 1) ∈ chainDomain := fun n ↦ ⟨n, rfl⟩
  refine ⟨(Set.countable_range fun n : ℕ ↦ (n : ℝ) + 1).mono ?_, ?_, ⟨⟨1, 0, by norm_num⟩, ?_⟩,
    ?_, ⟨fun n ↦ ⟨n + 1, hmem n⟩, ?_, fun n ↦ ?_⟩⟩
  · rintro r ⟨n, rfl⟩
    exact ⟨n, rfl⟩
  · intro r r' h
    exact Subtype.ext (by simpa [chainMap] using h)
  · simp [chainMap]
  · rintro ⟨n, hn⟩
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · simp [chainMap]
  · simp only [chainMap, Nat.cast_add, Nat.cast_one]
    ring

end NonLinearRepresentation
