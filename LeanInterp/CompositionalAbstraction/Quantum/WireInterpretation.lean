import LeanInterp.CompositionalAbstraction.Quantum.Classical
import LeanInterp.CompositionalAbstraction.Quantum.Abstraction

/-!
# Interpreting wires in a quantum circuit (Lorenz and Tull, Examples 61 and 63)

Example 63 asks when a set of quantum wires in a circuit can be read as a classical variable
`X`. The setting is the DAG `G` with an input `I`, a middle vertex `X` and an output `O`, and
edges `I → X`, `I → O` and `X → O`.

A **model of `G`** (Definition 59) has four boxes in `QC`:

* `s_I : I → e_{I,O} ⊗ e_{I,X}` hands the input to its two children (`e_{I,O}` is the wire
  from `I` to `O`, and so on);
* `c_X : e_{I,X} → X` computes `X`;
* `s_X : X → e_{X,O}` hands `X` to `O`;
* `c_O : e_{I,O} ⊗ e_{X,O} → O` computes the output.

Following the paper's footnote 41, `O` has no `s_O`. We define the queries of Section 7 for this
`G` by their diagrams: the overall channel `M⃗`, opening at `X` (`openX`), the channel
`M⃗_X` (`marginalX`) and interchange at `X` (`interchangeX`).

A quantum circuit made of an encoder `E`, a unitary `U` and a measurement `N` is a model of `G`
with `s_X = id` (`ofCircuit`, Example 61). A classical causal model is a model of `G` whose `s_I`
copies and whose `s_X` is the identity (`causal`, Equation (55)).

The abstraction conditions are the consistency equations of Section 7 for each kind of query:
input-output (`IOConsistent`), interchange (`InterchangeConsistent`, Equation (56)) and opening
(`OpeningConsistent`, Equation (57)). The paper says that (57) "strengthens" (56). We prove that
(57) implies (56) when the marginal `M⃗_X` is also consistent (`interchange_of_opening`). That
extra hypothesis is ours: without it, (57) says nothing about how the circuit prepares `H_X`.

## Main declarations

* `TriangleModel`, `TriangleModel.channel`, `openX`, `marginalX`, `interchangeX`.
* `TriangleModel.ofCircuit`: Example 61 for this `G`.
* `TriangleModel.causal` and its query formulas: Equation (55).
* `QC.interchange_consistent_of_opening`: opening and a consistent marginal give interchange.
* `TriangleModel.interchange_of_opening`: (57) and a consistent marginal give (56).
* `TriangleModel.openingModel`, `TriangleModel.openingAbstraction`: opening at `X` as a query
  model, and Equation (57) as a downward abstraction with channels `τ`.
* `TriangleModel.quantumWire`, `quantumWire_opening`, `quantumWireAbstraction`: the sanity
  check. Every classical causal model of `G` abstracts a model of `G` with a quantum wire at `X`,
  whose `s_X` measures it in a basis.
-/

namespace CompositionalAbstraction.Quantum

open CategoryTheory MonoidalCategory

namespace QC

/-- **Opening and a consistent marginal give interchange** (Section 7). This lemma is about
morphisms only, and we use it for every DAG below. An
interchange query is an opening query whose opened input is fed by a channel `m` from a second
copy of the inputs. If opening is consistent along `τ_I`, `τ_X`, `τ_O`, and `m` is consistent
along `τ_I`, `τ_X`, then the interchange query is consistent along `τ_I ⊗ τ_I`, `τ_O`. -/
theorem interchange_consistent_of_opening {IL IH XL XH OL OH : QC} {openL : IL ⊗ XL ⟶ OL}
    {openH : IH ⊗ XH ⟶ OH} {mL : IL ⟶ XL} {mH : IH ⟶ XH} {τI : IL ⟶ IH} {τX : XL ⟶ XH}
    {τO : OL ⟶ OH} (hopen : openL ≫ τO = (τI ⊗ₘ τX) ≫ openH) (hm : mL ≫ τX = τI ≫ mH) :
    ((IL ◁ mL) ≫ openL) ≫ τO = (τI ⊗ₘ τI) ≫ (IH ◁ mH) ≫ openH := by
  have hsplit : (τI ⊗ₘ τI) ≫ (IH ◁ mH) = τI ⊗ₘ (τI ≫ mH) := by
    have h := tensorHom_comp_tensorHom τI τI (𝟙 IH) mH
    rw [Category.comp_id] at h
    exact h
  rw [Category.assoc, hopen, ← Category.assoc, whiskerLeft_comp_tensorHom, hm, ← Category.assoc,
    hsplit]

/-- A **model of the DAG `I → X → O`, `I → O`** in `QC` (Definition 59, Example 63): the systems
on its wires and its four boxes. -/
structure TriangleModel where
  /-- The input `I`. -/
  I : QC
  /-- The wire `e_{I,O}`, carrying what the input passes straight to the output. -/
  edgeIO : QC
  /-- The wire `e_{I,X}`, carrying what the input passes to `X`. -/
  edgeIX : QC
  /-- The middle vertex `X`. -/
  X : QC
  /-- The wire `e_{X,O}`, carrying what `X` passes to the output. -/
  edgeXO : QC
  /-- The output `O`. -/
  O : QC
  /-- The box `s_I`, which hands the input to its two children. -/
  sI : I ⟶ edgeIO ⊗ edgeIX
  /-- The box `c_X`, which computes `X`. -/
  cX : edgeIX ⟶ X
  /-- The box `s_X`, which hands `X` to the output. -/
  sX : X ⟶ edgeXO
  /-- The box `c_O`, which computes the output. -/
  cO : edgeIO ⊗ edgeXO ⟶ O

namespace TriangleModel

variable (M : TriangleModel)

/-- **The overall channel `M⃗`** (Definition 59): the whole diagram `D(G, V_out)`, read as one
channel from `I` to `O`. -/
def channel : M.I ⟶ M.O := M.sI ≫ (M.edgeIO ◁ (M.cX ≫ M.sX)) ≫ M.cO

/-- The part of `s_I` sent to `O`: discard the wire `e_{I,X}`. -/
def toOutputWire : M.I ⟶ M.edgeIO := M.sI ≫ (M.edgeIO ◁ discard M.edgeIX) ≫ (ρ_ _).hom

/-- **The opening query `Open(X)`** (Section 7). Delete `c_X` and the wire `e_{I,X}` into it, and
make `X` a second input. -/
def openX : M.I ⊗ M.X ⟶ M.O := (M.toOutputWire ⊗ₘ M.sX) ≫ M.cO

/-- **The channel `M⃗_X`** (Section 7, `W = {X}`): the diagram up to `c_X`, with the other output
wire `e_{I,O}` discarded. -/
def marginalX : M.I ⟶ M.X := M.sI ≫ (discard M.edgeIO ▷ M.edgeIX) ≫ (λ_ _).hom ≫ M.cX

/-- **The interchange query `Inc(X)`** (Section 7). The first input feeds the rest of the model;
the second input determines `X` through `M⃗_X`. -/
def interchangeX : M.I ⊗ M.I ⟶ M.O := (M.I ◁ M.marginalX) ≫ M.openX

/-! ## Example 61: circuits as models of `G` -/

/-- **Example 61 for this `G`.** A circuit with an encoder `E` on two groups of wires, a unitary
(or any channel) `U` on the second group, and a final measurement `N`, as a model of `G`:
`s_I = E`, `c_X = U`, `s_X = id` and `c_O = N`. -/
abbrev ofCircuit {I HIO HIX HX O : QC} (E : I ⟶ HIO ⊗ HIX) (U : HIX ⟶ HX) (N : HIO ⊗ HX ⟶ O) :
    TriangleModel where
  I := I
  edgeIO := HIO
  edgeIX := HIX
  X := HX
  edgeXO := HX
  O := O
  sI := E
  cX := U
  sX := 𝟙 HX
  cO := N

/-- The overall channel of a circuit is the circuit itself: `N ∘ (id ⊗ U) ∘ E`. -/
theorem ofCircuit_channel {I HIO HIX HX O : QC} (E : I ⟶ HIO ⊗ HIX) (U : HIX ⟶ HX)
    (N : HIO ⊗ HX ⟶ O) : (ofCircuit E U N).channel = E ≫ (HIO ◁ U) ≫ N := by
  change E ≫ (HIO ◁ (U ≫ 𝟙 HX)) ≫ N = _
  rw [Category.comp_id]

/-! ## Equation (55): classical causal models -/

/-- **A classical causal model of `G`** (Equation (55)). `X` is computed by `c_X` from `I`, and
`O` by `c_O` from `I` and `X`. The input is copied to both children, so it must be purely
classical: only classical systems can be copied. -/
abbrev causal (I X O : QC) [Unique I.quantum] (cX : I ⟶ X) (cO : I ⊗ X ⟶ O) : TriangleModel where
  I := I
  edgeIO := I
  edgeIX := I
  X := X
  edgeXO := X
  O := O
  sI := copy I
  cX := cX
  sX := 𝟙 X
  cO := cO

section Causal

variable {I X O : QC} [Unique I.quantum] (cX : I ⟶ X) (cO : I ⊗ X ⟶ O)

/-- **Equation (55).** The overall channel of a causal model copies the input, computes `X` from
one copy, and computes `O` from the other copy and `X`. -/
theorem causal_channel : (causal I X O cX cO).channel = copy I ≫ (I ◁ cX) ≫ cO := by
  change copy I ≫ (I ◁ (cX ≫ 𝟙 X)) ≫ cO = _
  rw [Category.comp_id]

/-- Opening a causal model at `X` gives the mechanism `c_O` itself. -/
theorem causal_openX : (causal I X O cX cO).openX = cO := by
  change (copy I ≫ (I ◁ discard I) ≫ (ρ_ I).hom ⊗ₘ 𝟙 X) ≫ cO = cO
  rw [copy_discard_right, id_tensorHom_id, Category.id_comp]

/-- In a causal model, `M⃗_X` is the mechanism `c_X` itself. -/
theorem causal_marginalX : (causal I X O cX cO).marginalX = cX := by
  change copy I ≫ (discard I ▷ I) ≫ (λ_ I).hom ≫ cX = cX
  rw [← Category.assoc, ← Category.assoc, Category.assoc (copy I), copy_discard_left,
    Category.id_comp]

/-- In a causal model, interchange at `X` computes `X` from the second input with `c_X`, and
`O` from the first input and that `X`. -/
theorem causal_interchangeX : (causal I X O cX cO).interchangeX = (I ◁ cX) ≫ cO := by
  rw [interchangeX, causal_marginalX, causal_openX]

/-- In a causal model, the overall channel is interchange at `X` fed with two copies of the
input. -/
theorem causal_channel_eq_interchangeX :
    (causal I X O cX cO).channel = copy I ≫ (causal I X O cX cO).interchangeX := by
  rw [causal_channel, causal_interchangeX]

end Causal

/-! ## Abstraction conditions -/

variable {L H : TriangleModel}

/-- **Abstraction by input-output queries** (Example 63): channels `τ_I` and `τ_O` with
`τ_O ∘ L⃗ = H⃗ ∘ τ_I`. -/
def IOConsistent (τI : L.I ⟶ H.I) (τO : L.O ⟶ H.O) : Prop :=
  L.channel ≫ τO = τI ≫ H.channel

/-- **Equation (56), abstraction by interchange at `X`.** Interchange at `X` is consistent with
`τ_I` on both inputs and `τ_O` on the output. -/
def InterchangeConsistent (τI : L.I ⟶ H.I) (τO : L.O ⟶ H.O) : Prop :=
  L.interchangeX ≫ τO = (τI ⊗ₘ τI) ≫ H.interchangeX

/-- **Equation (57), abstraction by opening at `X`.** A channel `τ_X : H_X → X` (in practice a
measurement) such that opening at `X` is consistent. -/
def OpeningConsistent (τI : L.I ⟶ H.I) (τX : L.X ⟶ H.X) (τO : L.O ⟶ H.O) : Prop :=
  L.openX ≫ τO = (τI ⊗ₘ τX) ≫ H.openX

/-- The channel `M⃗_X` is consistent: reading `X` off the low-level wires with `τ_X` gives the
high-level `X`. -/
def MarginalConsistent (τI : L.I ⟶ H.I) (τX : L.X ⟶ H.X) : Prop :=
  L.marginalX ≫ τX = τI ≫ H.marginalX

/-- **Opening is stronger than interchange** (Example 63). Consistency for opening at `X`, with
a consistent `M⃗_X`, gives consistency for interchange at `X`. The second hypothesis is ours. -/
theorem interchange_of_opening {τI : L.I ⟶ H.I} {τX : L.X ⟶ H.X} {τO : L.O ⟶ H.O}
    (hopen : OpeningConsistent τI τX τO) (hmarg : MarginalConsistent τI τX) :
    InterchangeConsistent τI τO :=
  interchange_consistent_of_opening hopen hmarg

/-! ## Opening at `X` as a query model -/

/-- The query types for opening at `X`: the inputs `I ⊗ X` and the output `O`. -/
inductive OpenType
  /-- The inputs of `Open(X)`: the input `I` and the opened vertex `X`. -/
  | inputs
  /-- The output `O`. -/
  | output

/-- The single query `Open(X)`. -/
inductive OpenQuery : OpenType → OpenType → Type
  /-- The query `Open(X) : I ⊗ X → O`. -/
  | openX : OpenQuery .inputs .output

/-- The query signature with the one query `Open(X)`. -/
def openSignature : QuerySignature where
  Ty := OpenType
  Query := OpenQuery

/-- A model of `G` answers the query `Open(X)` (Section 7). -/
def openingModel (M : TriangleModel) : QueryModel openSignature QC where
  obj
    | .inputs => M.I ⊗ M.X
    | .output => M.O
  sem
    | .openX => M.openX

/-- **Abstraction by opening at `X`** (Example 63) as a downward abstraction with channels
`τ` (Definition 15 without determinism): from Equation (57) and epic `τ_I ⊗ τ_X` and `τ_O`. -/
def openingAbstraction {τI : L.I ⟶ H.I} {τX : L.X ⟶ H.X} {τO : L.O ⟶ H.O}
    [Epi (τI ⊗ₘ τX)] [Epi τO] (h : OpeningConsistent τI τX τO) :
    ChannelDownwardAbstraction (openingModel L) (openingModel H) where
  typeMap := id
  tau
    | .inputs => τI ⊗ₘ τX
    | .output => τO
  tau_epi
    | .inputs => inferInstanceAs (Epi (τI ⊗ₘ τX))
    | .output => inferInstanceAs (Epi τO)
  queryMap q := q
  consistent
    | .openX => h

/-! ## Sanity check: a quantum wire read as a classical variable -/

section QuantumWire

variable {I O : QC} [Unique I.quantum] {n : Type} [Fintype n] [DecidableEq n]
  (cX : I ⟶ ofClassical n) (cO : I ⊗ ofClassical n ⟶ O)

/-- A model of `G` that realises a classical causal model with a quantum wire at `X`. Its `c_X`
prepares the basis state `|x⟩⟨x|` of the value `x`, and its `s_X` measures it in that basis.
Unlike `ofCircuit`, here `s_X` is a measurement. -/
abbrev quantumWire : TriangleModel where
  I := I
  edgeIO := I
  edgeIX := I
  X := ofQuantum n
  edgeXO := ofClassical n
  O := O
  sI := copy I
  cX := cX ≫ prepareBasis
  sX := measureBasis
  cO := cO

/-- **Sanity check for Equation (57).** The model with a quantum wire at `X` abstracts to the
causal model by opening at `X`, with `τ_X` the basis measurement. -/
theorem quantumWire_opening :
    OpeningConsistent (L := quantumWire cX cO) (H := causal I (ofClassical n) O cX cO) (𝟙 I)
      measureBasis (𝟙 O) := by
  change ((copy I ≫ (I ◁ discard I) ≫ (ρ_ I).hom ⊗ₘ measureBasis) ≫ cO) ≫ 𝟙 O =
    (𝟙 I ⊗ₘ measureBasis) ≫ (causal I (ofClassical n) O cX cO).openX
  rw [Category.comp_id, causal_openX, copy_discard_right]

/-- The marginal `M⃗_X` of the model with a quantum wire is consistent with the causal model. -/
theorem quantumWire_marginal :
    MarginalConsistent (L := quantumWire cX cO) (H := causal I (ofClassical n) O cX cO) (𝟙 I)
      measureBasis := by
  change (quantumWire cX cO).marginalX ≫ (measureBasis : ofQuantum n ⟶ ofClassical n) =
    𝟙 I ≫ (causal I (ofClassical n) O cX cO).marginalX
  rw [causal_marginalX, Category.id_comp]
  change (copy I ≫ (discard I ▷ I) ≫ (λ_ I).hom ≫ cX ≫ prepareBasis) ≫ measureBasis = cX
  have hprep : (cX ≫ prepareBasis) ≫ measureBasis = cX := by
    rw [Category.assoc, prepareBasis_comp_measureBasis, Category.comp_id]
  have hcopy : copy I ≫ (discard I ▷ I) ≫ (λ_ I).hom ≫ cX = cX := by
    rw [← Category.assoc, ← Category.assoc, Category.assoc (copy I), copy_discard_left,
      Category.id_comp]
  simp only [Category.assoc] at hprep hcopy ⊢
  rw [hprep, hcopy]

/-- The model with a quantum wire at `X` therefore also abstracts by interchange at `X`. -/
theorem quantumWire_interchange :
    InterchangeConsistent (L := quantumWire cX cO) (H := causal I (ofClassical n) O cX cO) (𝟙 I)
      (𝟙 O) :=
  interchange_of_opening (quantumWire_opening cX cO) (quantumWire_marginal cX cO)

/-- The model with a quantum wire at `X` has the input-output behaviour of the causal model. -/
theorem quantumWire_io :
    IOConsistent (L := quantumWire cX cO) (H := causal I (ofClassical n) O cX cO) (𝟙 I)
      (𝟙 O) := by
  change (quantumWire cX cO).channel ≫ 𝟙 O = 𝟙 I ≫ (causal I (ofClassical n) O cX cO).channel
  rw [Category.comp_id, Category.id_comp, causal_channel]
  change copy I ≫ (I ◁ ((cX ≫ prepareBasis) ≫ measureBasis)) ≫ cO = _
  rw [Category.assoc, prepareBasis_comp_measureBasis, Category.comp_id]

/-- Measuring the quantum wire, with the input unchanged, is a split epimorphism. -/
instance isSplitEpi_id_tensor_measureBasis :
    IsSplitEpi (𝟙 I ⊗ₘ (measureBasis : ofQuantum n ⟶ ofClassical n)) :=
  IsSplitEpi.mk' ⟨𝟙 I ⊗ₘ prepareBasis, by
    have h := tensorHom_comp_tensorHom (𝟙 I) (prepareBasis : ofClassical n ⟶ ofQuantum n)
      (𝟙 I) measureBasis
    rw [Category.comp_id, prepareBasis_comp_measureBasis] at h
    exact h.trans (tensorHom_id_id _ _)⟩

/-- **Sanity check for `openingAbstraction`.** The model with a quantum wire at `X` abstracts to
the causal model by opening at `X`, with the basis measurement as `τ_X`. Its domain is a quantum
system, so Definition 14's determinism condition does not apply to it. -/
def quantumWireAbstraction :
    ChannelDownwardAbstraction (openingModel (quantumWire cX cO))
      (openingModel (causal I (ofClassical n) O cX cO)) :=
  openingAbstraction (τX := (measureBasis : ofQuantum n ⟶ ofClassical n)) (τO := 𝟙 O)
    (quantumWire_opening cX cO)

end QuantumWire

end TriangleModel

end QC

end CompositionalAbstraction.Quantum
