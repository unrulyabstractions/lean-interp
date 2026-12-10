import LeanInterp.CompositionalAbstraction.Quantum.WireInterpretation

/-!
# The quantum Geoguesser (Lorenz and Tull, Example 64)

A quantum model reads an image `I` and guesses its location `O`. The hypothesis is that it first
judges the weather `W` and the road type `R`, then the country `C`, then the location. The DAG
`G` has edges `I → W`, `I → R`, `W → C`, `R → C`, `W → O` and `C → O`.

A **model of `G`** (Definition 59) has these boxes in `QC`:

* `s_I : I → e_{I,W} ⊗ e_{I,R}`;
* `c_W : e_{I,W} → W` and `s_W : W → e_{W,O} ⊗ e_{W,C}`;
* `c_R : e_{I,R} → R` and `s_R : R → e_{R,C}`;
* `c_C : e_{W,C} ⊗ e_{R,C} → C` and `s_C : C → e_{C,O}`;
* `c_O : e_{W,O} ⊗ e_{C,O} → O`.

We define the overall channel and the queries at the vertex `R`: opening at `R`, the channel
`M⃗_R` and interchange at `R`. Opening consistency at `R` with a consistent `M⃗_R` gives
interchange consistency at `R` (`interchangeR_of_openingR`), by the general
`QC.interchange_consistent_of_open`. The condition at `W` is the same up to swapping inputs, and
the condition at `C` is not formalized.

## Main declarations

* `GeoModel`, `GeoModel.channel`, `openR`, `marginalR`, `interchangeR`.
* `GeoModel.causal`, `GeoModel.causal_openR`, `GeoModel.causal_marginalR`: the classical causal
  model and its queries.
* `GeoModel.interchangeR_of_openingR`.
* `GeoModel.quantumRoad_openingR`, `quantumRoad_interchangeR`: the sanity check. Every causal
  model abstracts a model with a quantum wire at `R`.
-/

namespace CompositionalAbstraction.Quantum

open CategoryTheory MonoidalCategory

namespace QC

/-- A **model of the Geoguesser DAG** in `QC` (Definition 59, Example 64): the systems on its
wires and its boxes. -/
structure GeoModel where
  /-- The input image `I`. -/
  I : QC
  /-- The wire `e_{I,W}`. -/
  edgeIW : QC
  /-- The wire `e_{I,R}`. -/
  edgeIR : QC
  /-- The weather `W`. -/
  W : QC
  /-- The wire `e_{W,O}`. -/
  edgeWO : QC
  /-- The wire `e_{W,C}`. -/
  edgeWC : QC
  /-- The road type `R`. -/
  R : QC
  /-- The wire `e_{R,C}`. -/
  edgeRC : QC
  /-- The country `C`. -/
  C : QC
  /-- The wire `e_{C,O}`. -/
  edgeCO : QC
  /-- The location `O`. -/
  O : QC
  /-- The box `s_I`. -/
  sI : I ⟶ edgeIW ⊗ edgeIR
  /-- The box `c_W`. -/
  cW : edgeIW ⟶ W
  /-- The box `s_W`. -/
  sW : W ⟶ edgeWO ⊗ edgeWC
  /-- The box `c_R`. -/
  cR : edgeIR ⟶ R
  /-- The box `s_R`. -/
  sR : R ⟶ edgeRC
  /-- The box `c_C`. -/
  cC : edgeWC ⊗ edgeRC ⟶ C
  /-- The box `s_C`. -/
  sC : C ⟶ edgeCO
  /-- The box `c_O`. -/
  cO : edgeWO ⊗ edgeCO ⟶ O

namespace GeoModel

variable (M : GeoModel)

/-- The part of the diagram after `c_R`: from the wire `e_{I,W}` and the vertex `R` to the
output. -/
def fromRoad : M.edgeIW ⊗ M.R ⟶ M.O :=
  ((M.cW ≫ M.sW) ⊗ₘ M.sR) ≫ (α_ _ _ _).hom ≫ (M.edgeWO ◁ (M.cC ≫ M.sC)) ≫ M.cO

/-- **The overall channel `M⃗ = ⟦D(G, V_out)⟧`** (Definition 59). -/
def channel : M.I ⟶ M.O := M.sI ≫ (M.edgeIW ◁ M.cR) ≫ M.fromRoad

/-- **Opening at `R`** (Section 7). Delete `c_R` and the wire `e_{I,R}` into it, and make `R` a
second input. -/
def openR : M.I ⊗ M.R ⟶ M.O :=
  ((M.sI ≫ (M.edgeIW ◁ discard M.edgeIR) ≫ (ρ_ _).hom) ▷ M.R) ≫ M.fromRoad

/-- **The channel `M⃗_R`** (Section 7, `W = {R}`): the diagram up to `c_R`, with the wire
`e_{I,W}` discarded. -/
def marginalR : M.I ⟶ M.R := M.sI ≫ (discard M.edgeIW ▷ M.edgeIR) ≫ (λ_ _).hom ≫ M.cR

/-- **Interchange at `R`** (Section 7): the second input determines `R` through `M⃗_R`. -/
def interchangeR : M.I ⊗ M.I ⟶ M.O := (M.I ◁ M.marginalR) ≫ M.openR

/-! ## The classical causal model -/

/-- **A classical causal model of the Geoguesser DAG** (Example 64). The image is copied to `c_W`
and `c_R`, and the weather is copied to `c_C` and `c_O`. -/
abbrev causal (I W R C O : QC) [Unique I.quantum] [Unique W.quantum] (cW : I ⟶ W) (cR : I ⟶ R)
    (cC : W ⊗ R ⟶ C) (cO : W ⊗ C ⟶ O) : GeoModel where
  I := I
  edgeIW := I
  edgeIR := I
  W := W
  edgeWO := W
  edgeWC := W
  R := R
  edgeRC := R
  C := C
  edgeCO := C
  O := O
  sI := copy I
  cW := cW
  sW := copy W
  cR := cR
  sR := 𝟙 R
  cC := cC
  sC := 𝟙 C
  cO := cO

section Causal

variable {I W R C O : QC} [Unique I.quantum] [Unique W.quantum] (cW : I ⟶ W) (cR : I ⟶ R)
  (cC : W ⊗ R ⟶ C) (cO : W ⊗ C ⟶ O)

/-- The causal model after `c_R`: compute the weather, copy it, compute the country from the
weather and the road, and the location from the weather and the country. -/
theorem causal_fromRoad : (causal I W R C O cW cR cC cO).fromRoad =
    ((cW ≫ copy W) ▷ R) ≫ (α_ W W R).hom ≫ (W ◁ cC) ≫ cO := by
  change ((cW ≫ copy W) ⊗ₘ 𝟙 R) ≫ (α_ W W R).hom ≫ (W ◁ (cC ≫ 𝟙 C)) ≫ cO = _
  rw [tensorHom_id, Category.comp_id]

/-- **Opening the causal model at `R`** (Example 64, right-hand side of the last equation): the
road is now an input, and everything else is computed as before. -/
theorem causal_openR : (causal I W R C O cW cR cC cO).openR =
    ((cW ≫ copy W) ▷ R) ≫ (α_ W W R).hom ≫ (W ◁ cC) ≫ cO := by
  rw [openR, causal_fromRoad]
  change ((copy I ≫ (I ◁ discard I) ≫ (ρ_ I).hom) ▷ R) ≫ _ = _
  rw [TriangleModel.copy_discard_right, id_whiskerRight, Category.id_comp]

/-- In the causal model, `M⃗_R` is the mechanism `c_R`. -/
theorem causal_marginalR : (causal I W R C O cW cR cC cO).marginalR = cR := by
  change copy I ≫ (discard I ▷ I) ≫ (λ_ I).hom ≫ cR = cR
  rw [← Category.assoc, ← Category.assoc, Category.assoc (copy I),
    TriangleModel.copy_discard_left, Category.id_comp]

end Causal

/-! ## Abstraction at `R` -/

variable {L H : GeoModel}

/-- **Abstraction by interchange at `R`** (Example 64, the left-hand condition). -/
def InterchangeRConsistent (τI : L.I ⟶ H.I) (τO : L.O ⟶ H.O) : Prop :=
  L.interchangeR ≫ τO = (τI ⊗ₘ τI) ≫ H.interchangeR

/-- **Abstraction by opening at `R`** (Example 64, the last condition): a channel
`τ_R : H_R → R` such that opening at `R` is consistent. -/
def OpeningRConsistent (τI : L.I ⟶ H.I) (τR : L.R ⟶ H.R) (τO : L.O ⟶ H.O) : Prop :=
  L.openR ≫ τO = (τI ⊗ₘ τR) ≫ H.openR

/-- The channel `M⃗_R` is consistent: reading `R` off the low-level wires gives the high-level
road type. -/
def MarginalRConsistent (τI : L.I ⟶ H.I) (τR : L.R ⟶ H.R) : Prop :=
  L.marginalR ≫ τR = τI ≫ H.marginalR

/-- **Opening at `R` is stronger than interchange at `R`**, given a consistent `M⃗_R`. The second
hypothesis is ours. -/
theorem interchangeR_of_openingR {τI : L.I ⟶ H.I} {τR : L.R ⟶ H.R} {τO : L.O ⟶ H.O}
    (hopen : OpeningRConsistent τI τR τO) (hmarg : MarginalRConsistent τI τR) :
    InterchangeRConsistent τI τO :=
  interchange_consistent_of_open hopen hmarg

/-! ## Sanity check: a quantum road wire -/

section QuantumRoad

variable {I W C O : QC} [Unique I.quantum] [Unique W.quantum] {n : Type} [Fintype n]
  [DecidableEq n] (cW : I ⟶ W) (cR : I ⟶ ofClassical n) (cC : W ⊗ ofClassical n ⟶ C)
  (cO : W ⊗ C ⟶ O)

/-- The causal model with the road type carried by a quantum wire: `c_R` prepares the basis
state of the road type, and `s_R` measures it in that basis. -/
abbrev quantumRoad : GeoModel :=
  { causal I W (ofClassical n) C O cW cR cC cO with
    R := ofQuantum n
    cR := cR ≫ prepareBasis
    sR := measureBasis }

/-- **Sanity check for Example 64.** The model with a quantum road wire abstracts to the causal
model by opening at `R`, with `τ_R` the basis measurement. -/
theorem quantumRoad_openingR :
    OpeningRConsistent (L := quantumRoad cW cR cC cO)
      (H := causal I W (ofClassical n) C O cW cR cC cO) (𝟙 I) measureBasis (𝟙 O) := by
  change (quantumRoad cW cR cC cO).openR ≫ 𝟙 O =
    (𝟙 I ⊗ₘ measureBasis) ≫ (causal I W (ofClassical n) C O cW cR cC cO).openR
  rw [Category.comp_id, causal_openR, openR]
  change ((copy I ≫ (I ◁ discard I) ≫ (ρ_ I).hom) ▷ ofQuantum n) ≫
    ((cW ≫ copy W) ⊗ₘ measureBasis) ≫ (α_ W W (ofClassical n)).hom ≫ (W ◁ (cC ≫ 𝟙 C)) ≫ cO = _
  have hswap : (𝟙 I ⊗ₘ measureBasis) ≫ ((cW ≫ copy W) ▷ ofClassical n) =
      (cW ≫ copy W) ⊗ₘ (measureBasis : ofQuantum n ⟶ ofClassical n) := by
    rw [← tensorHom_id]
    exact (tensorHom_comp_tensorHom _ _ _ _).trans
      (by rw [Category.id_comp, Category.comp_id]; rfl)
  rw [TriangleModel.copy_discard_right, id_whiskerRight, Category.id_comp, Category.comp_id,
    ← Category.assoc (𝟙 I ⊗ₘ measureBasis), hswap]

/-- The marginal `M⃗_R` of the model with a quantum road wire is consistent. -/
theorem quantumRoad_marginalR :
    MarginalRConsistent (L := quantumRoad cW cR cC cO)
      (H := causal I W (ofClassical n) C O cW cR cC cO) (𝟙 I) measureBasis := by
  change (copy I ≫ (discard I ▷ I) ≫ (λ_ I).hom ≫ cR ≫ prepareBasis) ≫ measureBasis =
    𝟙 I ≫ (causal I W (ofClassical n) C O cW cR cC cO).marginalR
  rw [causal_marginalR, Category.id_comp, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, prepareBasis_comp_measureBasis, Category.comp_id, ← Category.assoc,
    ← Category.assoc, Category.assoc (copy I), TriangleModel.copy_discard_left, Category.id_comp]

/-- The model with a quantum road wire therefore abstracts by interchange at `R` as well. -/
theorem quantumRoad_interchangeR :
    InterchangeRConsistent (L := quantumRoad cW cR cC cO)
      (H := causal I W (ofClassical n) C O cW cR cC cO) (𝟙 I) (𝟙 O) :=
  interchangeR_of_openingR (quantumRoad_openingR cW cR cC cO) (quantumRoad_marginalR cW cR cC cO)

end QuantumRoad

end GeoModel

end QC

end CompositionalAbstraction.Quantum
