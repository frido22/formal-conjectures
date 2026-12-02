/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Amplification.Matching
public import Amplification.Diagonalization

/-! # The order-four amplification bound -/

@[expose] public section

namespace UnitaryOrbitAmplification

open scoped Matrix.Norms.L2Operator

/-- The one-copy orbit distance of two normal complex matrices of order four is at most
√2 times their orbit distance after any positive number of repetitions. -/
theorem unitary_orbit_amplification.variants.order_four_bound (k : ℕ) (hk : 0 < k)
    (A B : Matrix (Fin 4) (Fin 4) ℂ) (hA : IsStarNormal A) (hB : IsStarNormal B) :
    orbitDist A B ≤ Real.sqrt 2 *
      orbitDist (Matrix.blockDiagonal fun _ : Fin k ↦ A) (Matrix.blockDiagonal fun _ : Fin k ↦ B) := by
  let _ : NeZero k := ⟨hk.ne'⟩
  change orbitDist A B ≤ Real.sqrt 2 * orbitDist (amplify k A) (amplify k B)
  obtain ⟨a, P, hP⟩ := Matrix.exists_unitary_diagonal_of_normal A hA
  obtain ⟨b, Q, hQ⟩ := Matrix.exists_unitary_diagonal_of_normal B hB
  change A = Unitary.conjStarAlgAut ℂ _ P (Matrix.diagonal a) at hP
  change B = Unitary.conjStarAlgAut ℂ _ Q (Matrix.diagonal b) at hQ
  rw [hP, hQ, orbitDist_conj, orbitDist_amplify_conj]
  obtain ⟨σ, hσ⟩ := order_four_matching_le_sqrt_two_amplified k a b
  exact (orbitDist_diagonal_match a b σ).trans
    ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hσ 0))).mpr hσ)

end UnitaryOrbitAmplification
