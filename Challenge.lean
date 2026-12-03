/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Block

/-! # Amplification for spectra with at most three values -/

@[expose] public section

namespace UnitaryOrbitAmplification

open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator-norm distance from $A$ to the unitary similarity orbit of $B$. -/
noncomputable def orbitDist (A B : Mat ι) : ℝ :=
  ⨅ U : Matrix.unitaryGroup ι ℂ, ‖A - star (U : Mat ι) * B * (U : Mat ι)‖

/-- Finite repetition preserves the orbit distance when each normal matrix has at most
three distinct eigenvalues, with arbitrary multiplicities. -/
theorem unitary_orbit_amplification.variants.three_spectral_values {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (A B : Matrix (Fin n) (Fin n) ℂ) (hA : IsStarNormal A) (hB : IsStarNormal B)
    (ha : (spectrum ℂ A).ncard ≤ 3) (hb : (spectrum ℂ B).ncard ≤ 3) :
    orbitDist (Matrix.blockDiagonal fun _ : Fin k ↦ A) (Matrix.blockDiagonal fun _ : Fin k ↦ B) =
      orbitDist A B := by
  sorry

end UnitaryOrbitAmplification
