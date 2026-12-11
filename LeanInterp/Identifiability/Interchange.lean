import LeanInterp.Identifiability.Mapping

/-!
# Interchange interventions and IIA (Méloux et al., Section 2.3 and Appendix A)

The "what-then-where" strategy tests a candidate algorithm against a network with **interchange
interventions**. Run the system on a *source* input and record the value of some variables. Run
it again on a *base* input, but force those variables to their recorded values. Read the output.
Doing this on the algorithm and on the network, with the variable and its group of neurons,
gives two outputs that should agree.

**Interchange intervention accuracy** (IIA, Definition 6) is the fraction of (base, source) pairs
on which they agree. A perfect IIA score `1` for every variable means that every such
intervention has the same effect on both sides (Section 2.3, `iia_eq_one_iff`).

We state the notation of Appendix A for any **system**: something that runs on an input under a
set of forced values and returns the value of each of its variables. A neural network is a
system whose variables are neurons. An algorithm is a system whose variables are its high-level
variables.

## Reading of Definition 5

The paper writes the high-level interchange as `(A_{A_k ← N[source, A_k]})[base, A_out]`. The
term `N[source, A_k]` reads the network at a high-level variable, which the notation does not
define. Following Geiger et al. (2022b), whom the appendix adapts, we read it as
`A[source, A_k]`: the value of `A_k` when the algorithm runs on the source. We also write
`II_high(A, …)` where the paper prints `II_high(N, …)`.

With this reading, IIA uses the mapping `τ` only through the group `V_k` and the read-out of the
output (`iiaOf_eq_of_group_eq`). The read-out maps `τ_k` of the intermediate variables never enter.

## Main declarations

* `System`, `System.read`, `System.interchange`: the notation of Appendix A and Definition 5.
* `iia`, `iiaOf`: Definition 6.
* `iia_eq_one_iff`: IIA is `1` exactly when every interchange agrees.
* `iiaOf_eq_of_group_eq`: IIA does not read `τ_k`.
* `IsPerfectMapping`: IIA `1` for every intermediate variable (Section 3, "perfect mapping").
-/

namespace Identifiability

/-- A **system** with inputs `In` and variables `V`: it runs on an input under forced values and
returns the value of every variable. `forced v = some a` forces the variable `v` to `a`; the
paper writes this intervention `N_{V_j ← v_j}` (Appendix A). -/
structure System (In : Type*) (V : Type*) (Val : V → Type*) where
  /-- The values of all variables when the system runs on `x` under the forced values. -/
  run : In → (∀ v, Option (Val v)) → ∀ v, Val v

namespace System

variable {In V : Type*} {Val : V → Type*} (S : System In V Val)

/-- **Value reading** (Appendix A): `N[x, ·]`, the values of all variables on the input `x`
with nothing forced. -/
def read (x : In) : ∀ v, Val v := S.run x fun _ ↦ none

open Classical in
/-- The forced values that copy the variables in `K` from the run on the source input `s`. -/
noncomputable def patch (s : In) (K : Set V) : ∀ v, Option (Val v) :=
  fun v ↦ if v ∈ K then some (S.read s v) else none

/-- **Interchange intervention** (Definition 5): run on the base input `b` while the variables in
`K` take the values they have on the source input `s`. The paper reads the output variables of
the result. -/
noncomputable def interchange (b s : In) (K : Set V) : ∀ v, Val v :=
  S.run b (S.patch s K)

end System

section IIA

variable {In : Type*} [Fintype In] {InL : Type*} {VL : Type*} {ValL : VL → Type*}
  {ι : Type*} {Val : ι → Type*} {O : Type*}

open Classical in
/-- **Interchange intervention accuracy** (Definition 6). The network `N` and the algorithm `A`
run on the same inputs, the network after the encoding `embed`. For every pair of a base `b` and
a source `s` among the algorithm's inputs, intervene on the variable `k` of `A` and on the group
`group` of `N`. Compare the outputs: `highOut` reads the algorithm's output and `lowOut` reads
the network's output as a high-level value. IIA is the fraction of the `|In|²` pairs on which they
agree. -/
noncomputable def iia (N : System InL VL ValL) (A : System In ι Val) (embed : In → InL)
    (group : Set VL) (k : ι) (highOut : (∀ j, Val j) → O) (lowOut : (∀ v, ValL v) → O) : ℝ :=
  (1 / (Fintype.card In : ℝ) ^ 2) * ∑ b, ∑ s,
    if highOut (A.interchange b s {k}) = lowOut (N.interchange (embed b) (embed s) group) then
      (1 : ℝ) else 0

/-- **Perfect IIA.** IIA is `1` exactly when every interchange intervention has the same effect on
the algorithm and on the network: for every base and every source the outputs agree. This is the
sense of the paper's remark that "a perfect IIA score (1) for all variables indicates that all
possible interventions produce the same effect" (Section 2.3). -/
theorem iia_eq_one_iff [Nonempty In] (N : System InL VL ValL) (A : System In ι Val)
    (embed : In → InL) (group : Set VL) (k : ι) (highOut : (∀ j, Val j) → O)
    (lowOut : (∀ v, ValL v) → O) :
    iia N A embed group k highOut lowOut = 1 ↔
      ∀ b s, highOut (A.interchange b s {k}) =
        lowOut (N.interchange (embed b) (embed s) group) := by
  classical
  have hcard : ((Fintype.card In : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2
    Fintype.card_ne_zero)
  have hsum : (∑ b, ∑ s, if highOut (A.interchange b s {k}) =
        lowOut (N.interchange (embed b) (embed s) group) then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun p : In × In ↦ highOut (A.interchange p.1 p.2 {k}) =
        lowOut (N.interchange (embed p.1) (embed p.2) group)).card : ℝ) := by
    rw [← Finset.sum_boole, ← Finset.univ_product_univ, Finset.sum_product]
  rw [iia, hsum, one_div, inv_mul_eq_one₀ hcard]
  have huniv : ((Fintype.card In : ℝ) ^ 2) = ((Finset.univ : Finset (In × In)).card : ℝ) := by
    simp [Finset.card_univ, Fintype.card_prod, sq]
  rw [huniv, eq_comm, Nat.cast_inj, Finset.card_filter_eq_iff]
  simp only [Finset.mem_univ, forall_const, Prod.forall]

end IIA

section Mapping

variable {In : Type*} [Fintype In] {InL : Type*} {VL : Type*} {ι : Type*} {Val : ι → Type*}

/-- **IIA of a mapping** (Definition 6): the network's group for `k` is `τ`'s group `V_k`, and the
network's output is read by `τ` at the algorithm's output variable `out`. -/
noncomputable def iiaOf (N : System InL VL fun _ ↦ ℝ) (A : System In ι Val) (embed : In → InL)
    (τ : Mapping VL ι Val) (out k : ι) : ℝ :=
  iia N A embed (τ.group k) k (fun a ↦ a out) (τ.value out)

/-- **IIA does not read the intermediate read-out maps.** Two mappings with the same group for `k`
and the same read-out of the output have the same IIA for `k`, whatever their read-out maps
`τ_k` are. -/
theorem iiaOf_eq_of_group_eq (N : System InL VL fun _ ↦ ℝ) (A : System In ι Val)
    (embed : In → InL) {τ τ' : Mapping VL ι Val} {out k : ι} (hk : τ.group k = τ'.group k)
    (hout : τ.value out = τ'.value out) :
    iiaOf N A embed τ out k = iiaOf N A embed τ' out k := by
  rw [iiaOf, iiaOf, hk, hout]

/-- **Perfect mapping** (Section 3): IIA is `1` for every variable in `inner`, the intermediate
variables of the candidate algorithm. -/
def IsPerfectMapping (N : System InL VL fun _ ↦ ℝ) (A : System In ι Val) (embed : In → InL)
    (τ : Mapping VL ι Val) (out : ι) (inner : Set ι) : Prop :=
  ∀ k ∈ inner, iiaOf N A embed τ out k = 1

/-- A mapping is perfect exactly when every interchange on every intermediate variable agrees. -/
theorem isPerfectMapping_iff [Nonempty In] (N : System InL VL fun _ ↦ ℝ) (A : System In ι Val)
    (embed : In → InL) (τ : Mapping VL ι Val) (out : ι) (inner : Set ι) :
    IsPerfectMapping N A embed τ out inner ↔
      ∀ k ∈ inner, ∀ b s, A.interchange b s {k} out =
        τ.value out (N.interchange (embed b) (embed s) (τ.group k)) := by
  simp only [IsPerfectMapping, iiaOf, iia_eq_one_iff]

end Mapping

end Identifiability
