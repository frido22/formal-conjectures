/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Block

/-! # Finite amplification for three spectral configurations -/

@[expose] public section

namespace UnitaryOrbitAmplification

open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator-norm distance from $A$ to the unitary similarity orbit of $B$. -/
noncomputable def orbitDist (A B : Mat ι) : ℝ :=
  ⨅ U : Matrix.unitaryGroup ι ℂ, ‖A - star (U : Mat ι) * B * (U : Mat ι)‖

/-- Finite repetition preserves the orbit distance when either spectrum has at most two values. -/
theorem unitary_orbit_amplification.variants.two_spectral_values {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (A B : Matrix (Fin n) (Fin n) ℂ) (hA : IsStarNormal A) (hB : IsStarNormal B)
    (h : (spectrum ℂ A).ncard ≤ 2 ∨ (spectrum ℂ B).ncard ≤ 2) :
    orbitDist (Matrix.blockDiagonal fun _ : Fin k ↦ A) (Matrix.blockDiagonal fun _ : Fin k ↦ B) =
      orbitDist A B := by
  sorry

/-- Finite repetition preserves the orbit distance for spectra on concentric circles. -/
theorem unitary_orbit_amplification.variants.concentric_circles {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (A B : Matrix (Fin n) (Fin n) ℂ) (hA : IsStarNormal A) (hB : IsStarNormal B)
    (c : ℂ) (r s : ℝ) (ha : spectrum ℂ A ⊆ Metric.sphere c r)
    (hb : spectrum ℂ B ⊆ Metric.sphere c s) :
    orbitDist (Matrix.blockDiagonal fun _ : Fin k ↦ A) (Matrix.blockDiagonal fun _ : Fin k ↦ B) =
      orbitDist A B := by
  sorry

/-- Finite repetition preserves the orbit distance for spectra on perpendicular lines. -/
theorem unitary_orbit_amplification.variants.perpendicular_lines {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (A B : Matrix (Fin n) (Fin n) ℂ) (hA : IsStarNormal A) (hB : IsStarNormal B)
    (c u : ℂ) (ha : spectrum ℂ A ⊆ Set.range (fun t : ℝ ↦ c + u * t))
    (hb : spectrum ℂ B ⊆ Set.range (fun t : ℝ ↦ c + u * (Complex.I * t))) :
    orbitDist (Matrix.blockDiagonal fun _ : Fin k ↦ A) (Matrix.blockDiagonal fun _ : Fin k ↦ B) =
      orbitDist A B := by
  sorry

end UnitaryOrbitAmplification
