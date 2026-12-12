import LeanInterp.WhichCircuit.EdgeVariants

/-!
# Eighths on the XOR network (post 4, finding G, sanity instance)

The XOR network of `XorNet.lean` outputs `1` on two canonical inputs and `0` on the other two. So
it has eight canonical pairs, and `cfMatrix_eighths` applies: every counterfactual mean of every
node mask is a multiple of `1/8`.

## Main declarations

* `xorNet_bitClass_card`: two canonical inputs in each bit class.
* `xorNet_card_canonicalPairs`: eight canonical pairs.
* `xorNet_cfMatrix_eighths`: every entry of every counterfactual matrix is `k / 8`.
-/

namespace WhichCircuit

/-- The canonical inputs of the XOR network with output bit `b` are the images of the bit pairs
whose XOR is `b`. -/
theorem xorNet_bitClass (b : Bool) :
    bitClass xorNet.toOneHidden.toPatchModel canonicalInputs b =
      (Finset.univ.filter fun c : Bool × Bool => xor c.1 c.2 = b).image canonicalInput := by
  ext x
  rw [bitClass, Finset.mem_filter, canonicalInputs, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨⟨c, -, rfl⟩, h⟩
    rw [OneHiddenNet.toPatchModel_logit, xorNet_outBit] at h
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨⟨c, Finset.mem_univ c, rfl⟩, ?_⟩
    rw [OneHiddenNet.toPatchModel_logit, xorNet_outBit]
    exact (Finset.mem_filter.mp hc).2

/-- Each bit class of the XOR network has two canonical inputs. -/
theorem xorNet_bitClass_card (b : Bool) :
    (bitClass xorNet.toOneHidden.toPatchModel canonicalInputs b).card = 2 := by
  rw [xorNet_bitClass, Finset.card_image_of_injective _ canonicalInput_injective]
  cases b <;> decide

/-- The XOR network has eight canonical pairs. -/
theorem xorNet_card_canonicalPairs :
    (canonicalPairs xorNet.toOneHidden.toPatchModel canonicalInputs).card = 8 := by
  rw [card_canonicalPairs, xorNet_bitClass_card, xorNet_bitClass_card]

/-- **On the XOR network, every counterfactual mean is a multiple of `1/8`**, for every node
mask. This is the hypothesis-free instance of `cfMatrix_eighths`. -/
theorem xorNet_cfMatrix_eighths (S : Finset (Fin 3)) :
    let m := cfMatrix xorNet.toOneHidden.toPatchModel S
      (canonicalPairs xorNet.toOneHidden.toPatchModel canonicalInputs)
    IsEighth m.suff ∧ IsEighth m.nec ∧ IsEighth m.compl ∧ IsEighth m.indep :=
  cfMatrix_eighths _ S _ (xorNet_bitClass_card true) (xorNet_bitClass_card false)

end WhichCircuit
