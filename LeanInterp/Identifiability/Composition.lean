import LeanInterp.Identifiability.XorCircuits

/-!
# Circuits of a network cut in two (Méloux et al., Section 4.3)

For a larger network, the paper cuts an MNIST model into a first half and a second half. It
enumerates the valid circuits of the second half on the activations that the first half
produces, and finds 3,209. It then argues: "any such valid circuit can include one of the
circuits of the second half as its continuation". So if the first half has a valid circuit, the
full network has at least 3,209 valid circuits.

We state the argument for any network that factors as `f₂ ∘ f₁`, with circuits of each half and a
way to glue a circuit of the first half to a circuit of the second half.

* `glue_valid`: a first-half circuit that reproduces the first half exactly, glued to a second-half
  circuit that is valid on the first half's outputs, is a valid circuit of the whole network.
* `encard_valid_le`: if gluing is one-to-one in the second circuit, the full network has at least
  as many valid circuits as the second half. The first half always has one exact circuit, the
  whole first half, so the bound needs no hypothesis on the first half's circuits.
* `glue_needs_exact`: the first-half circuit must reproduce the first half's activations exactly.
  Matching only the first half's predicted bits is not enough.
* `cutCircuit_first_half_not_exact`: conversely, a valid circuit of the whole network need not
  restrict to an exact circuit of the first half. The cut circuit of the XOR network is perfect,
  yet it changes the activation of `g'` on the input `(1, 1)`.
-/

namespace Identifiability

section Glue

variable {X Z Y C₁ C₂ C : Type*}

/-- **Gluing preserves validity.** The network computes `f₂ ∘ f₁`. Circuits of the first half run
by `run₁`, circuits of the second half by `run₂`, and a glued circuit runs the two in sequence. If
the first-half circuit `c₁` reproduces `f₁` on the data `D`, and `c₂` reproduces `f₂` on the
first half's outputs `f₁ '' D`, then the glued circuit reproduces `f₂ ∘ f₁` on `D`. -/
theorem glue_valid (f₁ : X → Z) (f₂ : Z → Y) (run₁ : C₁ → X → Z) (run₂ : C₂ → Z → Y)
    (run : C → X → Y) (glue : C₁ → C₂ → C)
    (hglue : ∀ c₁ c₂ x, run (glue c₁ c₂) x = run₂ c₂ (run₁ c₁ x)) {D : Set X} {c₁ : C₁}
    (h₁ : ∀ x ∈ D, run₁ c₁ x = f₁ x) {c₂ : C₂} (h₂ : ∀ z ∈ f₁ '' D, run₂ c₂ z = f₂ z) :
    ∀ x ∈ D, run (glue c₁ c₂) x = f₂ (f₁ x) := by
  intro x hx
  rw [hglue, h₁ x hx, h₂ _ ⟨x, hx, rfl⟩]

/-- **The lower bound of Section 4.3.** If some first-half circuit reproduces the first half on
the data, and gluing is one-to-one in the second-half circuit, then the full network has at least
as many valid circuits as the second half. Counts are in `ℕ∞`, so infinite sets are allowed. -/
theorem encard_valid_le (f₁ : X → Z) (f₂ : Z → Y) (run₁ : C₁ → X → Z) (run₂ : C₂ → Z → Y)
    (run : C → X → Y) (glue : C₁ → C₂ → C)
    (hglue : ∀ c₁ c₂ x, run (glue c₁ c₂) x = run₂ c₂ (run₁ c₁ x))
    (hinj : ∀ c₁, Function.Injective (glue c₁)) {D : Set X} {c₁ : C₁}
    (h₁ : ∀ x ∈ D, run₁ c₁ x = f₁ x) :
    {c₂ | ∀ z ∈ f₁ '' D, run₂ c₂ z = f₂ z}.encard ≤
      {c | ∀ x ∈ D, run c x = f₂ (f₁ x)}.encard := by
  rw [← (hinj c₁).encard_image]
  apply Set.encard_le_encard
  rintro _ ⟨c₂, hc₂, rfl⟩
  exact glue_valid f₁ f₂ run₁ run₂ run glue hglue h₁ hc₂

/-- Three circuits of a one-bit second half: two copy the bit, one always outputs `0`. -/
def runSecond : Fin 3 → Bool → Bool
  | 0, z => z
  | 1, z => z && z
  | 2, _ => false

/-- **Sanity check: the hypotheses of the lower bound hold.** The first half and the second half
are the identity on bits. The first half's only circuit is itself. The second half has three
circuits, of which two are valid. Gluing pairs the circuits. The second half has exactly two valid
circuits, and the bound gives at least two valid circuits of the whole network. -/
theorem encard_valid_le_example :
    {c₂ : Fin 3 | ∀ z ∈ (id : Bool → Bool) '' Set.univ, runSecond c₂ z = id z}.encard = 2 ∧
      2 ≤ {c : Unit × Fin 3 | ∀ x ∈ (Set.univ : Set Bool),
        runSecond c.2 (id x) = id (id x)}.encard := by
  have hset : {c₂ : Fin 3 | ∀ z ∈ (id : Bool → Bool) '' Set.univ, runSecond c₂ z = id z} =
      {0, 1} := by
    ext c₂
    fin_cases c₂ <;> simp [runSecond]
  have h := encard_valid_le (X := Bool) (C₁ := Unit) id id (fun _ ↦ id) runSecond
    (fun c x ↦ runSecond c.2 (id x)) Prod.mk (fun _ _ _ ↦ rfl)
    (fun _ ↦ Prod.mk_right_injective _) (D := Set.univ) (c₁ := ()) (fun _ _ ↦ rfl)
  rw [hset, Set.encard_pair (by decide)] at h
  exact ⟨by rw [hset, Set.encard_pair (by decide)], h⟩

end Glue

/-- **The first half must be reproduced exactly.** A first-half circuit that only predicts the
same bit as the first half (here `0.9` where the first half outputs `1`) can break a second-half
circuit that is valid on the first half's true outputs. In this example the data are one point,
the second-half circuit returns `1` exactly above `0.95`, and the glued circuit predicts `0`
where the network predicts `1`. -/
theorem glue_needs_exact :
    let f₁ : Unit → ℝ := fun _ ↦ 1
    let c₁ : Unit → ℝ := fun _ ↦ 9 / 10
    let f₂ : ℝ → Bool := predict
    let c₂ : ℝ → Bool := fun z ↦ decide ((19 : ℝ) / 20 < z)
    (∀ x, predict (c₁ x) = predict (f₁ x)) ∧ (∀ z ∈ Set.range f₁, c₂ z = f₂ z) ∧
      c₂ (c₁ ()) ≠ f₂ (f₁ ()) := by
  refine ⟨fun _ ↦ by norm_num [predict], ?_, by norm_num [predict]⟩
  rintro _ ⟨_, rfl⟩
  norm_num [predict]

/-- **A valid circuit need not split into valid halves.** Cut the XOR network after layer 2. The
cut circuit is perfect for the whole network (`cutCircuit_isPerfect`), but on the input `(1, 1)`
its first half gives `g'` the activation `2`, where the network gives `1`. So its first half is not
an exact circuit of the first half. -/
theorem cutCircuit_first_half_not_exact :
    xorNet.IsPerfectCircuit xorData xorOut cutCircuit ∧
      xorNet.circuitState cutCircuit (bitInput (true, true)) (2, 0) ≠
        xorNet.state (fun _ ↦ none) (bitInput (true, true)) (2, 0) := by
  refine ⟨cutCircuit_isPerfect, ?_⟩
  simp only [MLP.circuitState, xorNet_stateWith_g', xorNet_stateWith_g, xorNet_stateWith_k,
    xorNet_stateWith_input, xorNet_state_g', xorNet_state_g, xorNet_state_k, xorNet_state_a,
    xorNet_state_b]
  norm_num [cutCircuit, MLP.graph, bitInput, relu]

end Identifiability
