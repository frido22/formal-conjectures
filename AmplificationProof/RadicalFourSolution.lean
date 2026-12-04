/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.RadicalFourIrreducible
public import AmplificationProof.RadicalFourCyclic
public import AmplificationProof.RadicalFourNoMatching
public import AmplificationProof.RadicalFourNegative
public import AmplificationProof.RadicalFourOutputKernel
public import AmplificationProof.RadicalFourSourceInertia

/-! # An irreducible four-dimensional normal pair of exact orbit distance one

The input spin pencil has five negative eigenvalues. At unit cutoff the output
pencil has a four-dimensional kernel and at least two negative eigenvalues.
The resulting lower bound survives every finite amplification. The identity
alignment attains it, and the aligned pair has scalar commutant.
-/

@[expose] public section

namespace UnitaryOrbitAmplification.RadicalFourExample

open scoped Matrix.Norms.L2Operator

/-- At the unit cutoff the shifted physical output has at least six nonpositive eigenvalues. -/
theorem output_physical_nonpositive : 6 ≤ nonpositiveCount (RealFourSpin.pencil K B + 1) := by
  have h := shiftedOutputForm_isHermitian K_hermitian
  rw [← (shiftedOutputForm_inertia K_hermitian).2, weak_count_add_nullity _ h]
  exact Nat.add_le_add (shiftedOutput_two_negatives h) shiftedOutput_four_kernel

/-- The exact amplified orbit distance at every positive copy count. -/
theorem amplified_distance (k : ℕ) [NeZero k] :
    orbitDist (amplify k A) (amplify k B) = 1 := by
  apply le_antisymm (stable_upper k)
  apply RealFourSpin.unit_lower K K_hermitian
  rw [source_physical_negative]
  exact output_physical_nonpositive

/-- The identity is optimal already on the four-dimensional pair. -/
theorem scalar_distance : orbitDist A B = 1 := by
  apply le_antisymm ((orbitDist_le A B 1).trans (by simpa using physical_upper))
  rw [← amplified_distance 1]
  exact orbitDist_amplify_le 1 A B

/-- With four distinct eigenvalues on each side, every spectral permutation costs
more than the exact amplified orbit distance by at least nine ten-thousandths. -/
theorem matching_gap (k : ℕ) [NeZero k] (b : Four → ℂ) (U : Matrix.unitaryGroup Four ℂ)
    (hb : B = Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal b)) (σ : Equiv.Perm (Four × Fin k)) :
    ∃ p, orbitDist (amplify k A) (amplify k B) + 9/10000 < ‖inputSite p.1-b (σ p).1‖ := by
  rw [amplified_distance, show (1 : ℝ) + 9/10000 = 10009/10000 by norm_num]
  exact every_spectral_matching_far k b U hb σ

end UnitaryOrbitAmplification.RadicalFourExample
