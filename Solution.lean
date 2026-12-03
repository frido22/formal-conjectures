/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.ThreeSiteSolution

/-! # Finite amplification with at most three spectral values on each side -/

@[expose] public section

namespace UnitaryOrbitAmplification

/-- Finite repetition preserves the orbit distance when each normal matrix has at most
three distinct eigenvalues, with arbitrary multiplicities. -/
theorem unitary_orbit_amplification.variants.three_spectral_values {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (A B : Matrix (Fin n) (Fin n) ℂ) (hA : IsStarNormal A) (hB : IsStarNormal B)
    (ha : (spectrum ℂ A).ncard ≤ 3) (hb : (spectrum ℂ B).ncard ≤ 3) :
    orbitDist (Matrix.blockDiagonal fun _ : Fin k ↦ A) (Matrix.blockDiagonal fun _ : Fin k ↦ B) =
      orbitDist A B := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero k := ⟨hk.ne'⟩
  exact orbitDist_amplify_normal_three_values k A B hA hB ha hb

end UnitaryOrbitAmplification
