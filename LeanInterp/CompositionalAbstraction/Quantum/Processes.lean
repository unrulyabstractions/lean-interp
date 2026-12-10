import LeanInterp.CompositionalAbstraction.Quantum.Monoidal

/-!
# The processes of Figure 2 (Lorenz and Tull, Example 57)

Figure 2 of the paper lists the processes of `QC` that its quantum models are built from:
partial traces, unitary gates, controlled unitaries, quantum channels, density matrices, pure
basis states, measurements, encoders of classical data into quantum states, classical
probability channels and probability distributions. This file builds each of them and proves
two claims of Example 57:

* the morphisms between purely quantum systems are exactly the CPTP maps (`channelEquiv`);
* the states of a quantum system are exactly its density matrices (`stateEquiv`).

**Plain intuition.** A **density matrix** is a positive semidefinite matrix of trace one: the
state of a quantum system. A **unitary gate** rotates the state. A **measurement** turns a
quantum state into a random classical outcome; outcome `x` has probability `Tr(M_x ρ)`. An
**encoder** does the reverse: it prepares the state `ρ_x` from the classical value `x`.

## Main declarations

* `QC.ofQuantum n`, `QC.ofClassical X`: a purely quantum and a purely classical system.
* `QC.ofBlocks`: a process from its blocks `f(y | x)`.
* `QC.channel`, `QC.channelEquiv`: quantum channels are the CPTP maps.
* `QC.state`, `QC.stateEquiv`, `QC.basisState`: states are density matrices.
* `QC.unitaryGate`, `QC.controlledUnitary`, `QC.measure`, `QC.measureBasis`, `QC.prepare`,
  `QC.prepareBasis`, `QC.stochastic`, `QC.distribution`, `QC.partialTrace`.
* `QC.prepareBasis_comp_measureBasis`: preparing a basis state and measuring it in the same
  basis returns the classical value unchanged.
-/

namespace CompositionalAbstraction.Quantum

open CategoryTheory MonoidalCategory Matrix
open scoped ComplexOrder

namespace QC

variable {m n X Y : Type}

/-- A **purely quantum system** `H = ℂ^n`, with a trivial classical part: a thick wire. -/
abbrev ofQuantum (n : Type) [Fintype n] [DecidableEq n] : QC := ⟨n, Unit⟩

/-- A **purely classical system** with values `X`, with a trivial quantum part: a thin wire. -/
abbrev ofClassical (X : Type) [Fintype X] [DecidableEq X] : QC := ⟨Unit, X⟩

/-! ## Processes from their blocks -/

/-- A process given by its blocks `f(y | x)`: each block is in Kraus form, and the blocks for one
input `x` jointly preserve the trace (in coordinates). -/
def ofBlocks {A B : QC} (F : A.classical → B.classical → Superop B.quantum A.quantum)
    (hcp : ∀ x y, (F x y).IsKraus)
    (htp : ∀ x i j, ∑ y, ∑ k, F x y (k, k) (i, j) = if i = j then 1 else 0) : A ⟶ B where
  mat b a := F a.1 b.1 b.2 a.2
  isKraus := hcp
  tracePreserving := (tracePreserving_iff_sum _).2 htp

/-- The blocks of `ofBlocks F` are the given superoperators. -/
@[simp] theorem block_ofBlocks {A B : QC}
    (F : A.classical → B.classical → Superop B.quantum A.quantum)
    (hcp : ∀ x y, (F x y).IsKraus)
    (htp : ∀ x i j, ∑ y, ∑ k, F x y (k, k) (i, j) = if i = j then 1 else 0)
    (x : A.classical) (y : B.classical) : block (ofBlocks F hcp htp).mat x y = F x y := rfl

/-- Trace preservation of a single superoperator, in coordinates: the diagonal output
coefficients sum to `1` on diagonal inputs and to `0` elsewhere. -/
theorem isTracePreserving_iff_sum [Fintype m] [Fintype n] [DecidableEq n] (S : Superop m n) :
    S.IsTracePreserving ↔ ∀ i j, ∑ k, S (k, k) (i, j) = if i = j then 1 else 0 := by
  classical
  have h := (tracePreserving_iff (A := ofQuantum n) (B := ofQuantum m)
    (fun b a ↦ S b.2 a.2)).symm.trans (tracePreserving_iff_sum _)
  simp only [Fintype.sum_unique, forall_const] at h
  exact Iff.trans ⟨fun hS _ a ↦ hS a, fun hS a ↦ hS () a⟩ h

/-! ## Quantum channels are the CPTP maps -/

/-- A **quantum channel** between purely quantum systems, from a CPTP superoperator. -/
def channel [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (S : Superop m n)
    (hcp : S.IsKraus) (htp : S.IsTracePreserving) :
    ofQuantum n ⟶ ofQuantum m :=
  ofBlocks (fun _ _ ↦ S) (fun _ _ ↦ hcp) fun _ i j ↦ by
    rw [Fintype.sum_unique]
    exact (isTracePreserving_iff_sum S).1 htp i j

/-- **Example 57: quantum channels are precisely CPTP maps.** Morphisms between purely quantum
systems correspond exactly to superoperators that are completely positive (footnote 40) and
trace preserving. -/
def channelEquiv [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    (ofQuantum n ⟶ ofQuantum m) ≃
    {S : Superop m n // S.IsCompletelyPositive ∧ S.IsTracePreserving} where
  toFun f := ⟨block f.mat () (), (f.isKraus () ()).isCompletelyPositive, by
    have h := (tracePreserving_iff f.mat).1 f.tracePreserving ()
    simp only [Fintype.sum_unique] at h
    exact fun a ↦ h a⟩
  invFun S := channel S.val S.property.1.isKraus S.property.2
  left_inv f := by
    ext ⟨⟨⟩, kl⟩ ⟨⟨⟩, ij⟩
    rfl
  right_inv _ := rfl

/-! ## States are density matrices -/

/-- The superoperator of a state `ρ`: it sends the number `1` to the operator `ρ`. -/
def stateBlock (ρ : Matrix n n ℂ) : Superop n Unit := fun kl _ ↦ ρ kl.1 kl.2

/-- The Choi matrix of the state superoperator is `ρ` itself, reindexed. -/
theorem choi_stateBlock (ρ : Matrix n n ℂ) :
    (stateBlock ρ).choi = ρ.submatrix (Equiv.prodPUnit n) (Equiv.prodPUnit n) := rfl

/-- The state superoperator is completely positive exactly when `ρ` is positive semidefinite. -/
theorem isKraus_stateBlock_iff [Finite n] (ρ : Matrix n n ℂ) :
    (stateBlock ρ).IsKraus ↔ ρ.PosSemidef := by
  rw [Superop.isKraus_iff_choi_posSemidef, choi_stateBlock, posSemidef_submatrix_equiv]

/-- The trace of a density matrix, in coordinates. -/
theorem stateBlock_trace [Fintype n] (ρ : Matrix n n ℂ) :
    (∑ k, stateBlock ρ (k, k) ((), ())) = trace ρ := rfl

/-- A **state** of a quantum system from a density matrix `ρ`: positive semidefinite with trace
one (Figure 2). -/
def state [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (htr : trace ρ = 1) :
    unit ⟶ ofQuantum n :=
  ofBlocks (fun _ _ ↦ stateBlock ρ) (fun _ _ ↦ (isKraus_stateBlock_iff ρ).2 hρ)
    fun _ _ _ ↦ by simp only [Fintype.sum_unique, stateBlock_trace, htr]; rfl

/-- **States are density matrices** (Example 57). The states `I ⟶ H` of a quantum system are
exactly the positive semidefinite matrices of trace one. -/
def stateEquiv [Fintype n] [DecidableEq n] :
    (unit ⟶ ofQuantum n) ≃ {ρ : Matrix n n ℂ // ρ.PosSemidef ∧ trace ρ = 1} where
  toFun f := ⟨fun k l ↦ f.mat ((), k, l) ((), (), ()), by
    refine ⟨(isKraus_stateBlock_iff _).1 (f.isKraus () ()), ?_⟩
    have h := (tracePreserving_iff_sum f.mat).1 f.tracePreserving () () ()
    simp only [Fintype.sum_unique, ↓reduceIte] at h
    exact h⟩
  invFun ρ := state ρ.val ρ.property.1 ρ.property.2
  left_inv f := by
    ext ⟨⟨⟩, kl⟩ ⟨⟨⟩, ⟨⟩, ⟨⟩⟩
    rfl
  right_inv _ := rfl

/-- The projector `|i⟩⟨i|` onto a basis vector is a density matrix. -/
theorem single_posSemidef [DecidableEq n] (i : n) : (Matrix.single i i (1 : ℂ)).PosSemidef := by
  have h : Matrix.single i i (1 : ℂ) = diagonal (Pi.single i 1) := by
    ext k l
    by_cases hkl : k = l
    · subst hkl
      by_cases hk : k = i
      · simp [hk]
      · simp [hk, Ne.symm hk]
    · rw [diagonal_apply_ne _ hkl, Matrix.single_apply]
      exact ite_eq_right fun h ↦ hkl (h.1.symm.trans h.2)
  rw [h, posSemidef_diagonal_iff]
  intro k
  by_cases hk : k = i <;> simp [hk]

/-- The pure **basis state** `|i⟩⟨i|` (Figure 2 shows `|0⟩⟨0|`). -/
def basisState [Fintype n] [DecidableEq n] (i : n) : unit ⟶ ofQuantum n :=
  state (Matrix.single i i 1) (single_posSemidef i) (by simp)

/-! ## Unitary gates -/

/-- The map `a ↦ K a Kᴴ` preserves the trace when `Kᴴ K = 1`. -/
theorem isTracePreserving_kraus [Fintype m] [Fintype n] [DecidableEq n] (K : Matrix m n ℂ)
    (hK : Kᴴ * K = 1) :
    (Superop.kraus K).IsTracePreserving := fun a ↦ by
  rw [Superop.apply_kraus, Matrix.trace_mul_cycle, hK, Matrix.one_mul]

/-- A **unitary gate** `a ↦ U a Uᴴ` (Figure 2). -/
def unitaryGate [Fintype n] [DecidableEq n] (U : Matrix.unitaryGroup n ℂ) :
    ofQuantum n ⟶ ofQuantum n :=
  channel (Superop.kraus U) (Superop.isKraus_kraus _)
    (isTracePreserving_kraus _ (Matrix.mem_unitaryGroup_iff'.1 U.property))

/-- A **controlled unitary** with classical control `X` (Figure 2): on control value `x` it
applies the gate `U x` to the quantum input. -/
def controlledUnitary [Fintype n] [DecidableEq n] [Fintype X] [DecidableEq X]
    (U : X → Matrix.unitaryGroup n ℂ) : (⟨n, X⟩ : QC) ⟶ ofQuantum n :=
  ofBlocks (fun x _ ↦ Superop.kraus (U x)) (fun _ _ ↦ Superop.isKraus_kraus _) fun x i j ↦ by
    rw [Fintype.sum_unique]
    exact (isTracePreserving_iff_sum _).1
      (isTracePreserving_kraus _ (Matrix.mem_unitaryGroup_iff'.1 (U x).property)) i j

/-! ## Measurements and encoders -/

/-- The superoperator `a ↦ Tr(M a)` of one measurement outcome with effect `M`. -/
def measureBlock (M : Matrix n n ℂ) : Superop Unit n := fun _ ij ↦ M ij.2 ij.1

/-- The Choi matrix of `a ↦ Tr(M a)` is the transpose of `M`, reindexed. -/
theorem choi_measureBlock (M : Matrix n n ℂ) :
    (measureBlock M).choi = Mᵀ.submatrix (Equiv.punitProd n) (Equiv.punitProd n) := rfl

/-- **A measurement** with outcomes `X` (Figure 2), given by a POVM: positive semidefinite
effects `M x` that sum to the identity. Outcome `x` has probability `Tr(M_x ρ)`. -/
def measure [Fintype n] [DecidableEq n] [Fintype X] [DecidableEq X] (M : X → Matrix n n ℂ)
    (hM : ∀ x, (M x).PosSemidef) (hsum : ∑ x, M x = 1) :
    ofQuantum n ⟶ ofClassical X :=
  ofBlocks (fun _ x ↦ measureBlock (M x))
    (fun _ x ↦ by
      rw [Superop.isKraus_iff_choi_posSemidef, choi_measureBlock, posSemidef_submatrix_equiv]
      exact (hM x).transpose)
    fun _ i j ↦ by
      have h := congrFun (congrFun hsum j) i
      simp only [Matrix.sum_apply, Matrix.one_apply] at h
      simp only [measureBlock, Fintype.sum_unique, h, eq_comm]

/-- The measurement in the computational basis: effects `|x⟩⟨x|`. -/
def measureBasis [Fintype n] [DecidableEq n] : ofQuantum n ⟶ ofClassical n :=
  measure (fun x ↦ Matrix.single x x 1) single_posSemidef (by
    ext k l
    rw [Matrix.sum_apply]
    by_cases hkl : k = l
    · subst hkl
      simp [Matrix.single_apply]
    · rw [Matrix.one_apply_ne hkl]
      exact Finset.sum_eq_zero fun x _ ↦ by
        rw [Matrix.single_apply]
        exact ite_eq_right fun h ↦ hkl (h.1.symm.trans h.2))

/-- An **encoder** from classical values into a quantum system (Figure 2): on value `x` it
prepares the density matrix `ρ x`. -/
def prepare [Fintype n] [DecidableEq n] [Fintype X] [DecidableEq X] (ρ : X → Matrix n n ℂ)
    (hρ : ∀ x, (ρ x).PosSemidef) (htr : ∀ x, trace (ρ x) = 1) :
    ofClassical X ⟶ ofQuantum n :=
  ofBlocks (fun x _ ↦ stateBlock (ρ x)) (fun x _ ↦ (isKraus_stateBlock_iff _).2 (hρ x))
    fun x _ _ ↦ by simp only [Fintype.sum_unique, stateBlock_trace, htr]; rfl

/-- The encoder that prepares the basis state `|x⟩⟨x|` from the value `x`. -/
def prepareBasis [Fintype n] [DecidableEq n] : ofClassical n ⟶ ofQuantum n :=
  prepare (fun x ↦ Matrix.single x x 1) single_posSemidef (fun _ ↦ by simp)

/-- **Preparing and measuring in the same basis returns the classical value.** This is the
equation `τ ∘ τ⁻¹ = id` used in Example 77. -/
theorem prepareBasis_comp_measureBasis [Fintype n] [DecidableEq n] :
    prepareBasis ≫ measureBasis = 𝟙 (ofClassical n) := by
  ext ⟨y, ⟨⟩, ⟨⟩⟩ ⟨x, ⟨⟩, ⟨⟩⟩
  rw [comp_mat, Matrix.mul_apply, id_mat, Matrix.one_apply]
  simp only [prepareBasis, measureBasis, prepare, measure, ofBlocks, measureBlock, stateBlock,
    Matrix.single_apply, Fintype.sum_prod_type, Fintype.sum_unique, ite_and, mul_ite, mul_one,
    mul_zero]
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp [Ne.symm hxy]

/-- The basis measurement is a split epimorphism: preparing the basis state is a section. So it
can serve as an abstraction map `τ`, which must be epic (Definition 14). -/
instance isSplitEpi_measureBasis [Fintype n] [DecidableEq n] :
    IsSplitEpi (measureBasis : ofQuantum n ⟶ ofClassical n) :=
  IsSplitEpi.mk' ⟨prepareBasis, prepareBasis_comp_measureBasis⟩

/-! ## Classical channels -/

/-- A **classical probability channel** `c : X → Y` (Figure 2): a stochastic matrix, with
`p x y` the probability of output `y` on input `x`. -/
def stochastic [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (p : X → Y → ℝ)
    (hp : ∀ x y, 0 ≤ p x y) (hsum : ∀ x, ∑ y, p x y = 1) :
    ofClassical X ⟶ ofClassical Y :=
  ofBlocks (fun x y ↦ (p x y : ℂ) • (1 : Superop Unit Unit))
    (fun x y ↦ Superop.isKraus_one.smul _ (hp x y))
    fun x _ _ ↦ by
      simp only [Fintype.sum_unique, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, ite_true]
      exact_mod_cast hsum x

/-- A **probability distribution** `ω` over `X` (Figure 2), as a state of a classical system. -/
def distribution [Fintype X] [DecidableEq X] (ω : X → ℝ) (hω : ∀ x, 0 ≤ ω x)
    (hsum : ∑ x, ω x = 1) : unit ⟶ ofClassical X :=
  stochastic (X := Unit) (fun _ x ↦ ω x) (fun _ ↦ hω) fun _ ↦ hsum

/-- **Sanity check for `distribution`**: the point distribution at `x₀`. -/
def pointDistribution [Fintype X] [DecidableEq X] (x₀ : X) : unit ⟶ ofClassical X :=
  distribution (fun x ↦ if x = x₀ then 1 else 0) (fun _ ↦ by split_ifs <;> norm_num)
    (by simp)

/-! ## Partial trace -/

/-- The **partial trace** on `A` (Figure 2): discard the system `A` and keep `B`. -/
def partialTrace (A B : QC) : A ⊗ B ⟶ B := (discard A ▷ B) ≫ (λ_ B).hom

end QC

end CompositionalAbstraction.Quantum
