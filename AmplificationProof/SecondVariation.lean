/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.RankOneInertia

/-! # Positivity of the norm bound for a Hermitian dilation -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix Filter Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {J K I : Type*} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype I] [DecidableEq I]

/-- The second-order Schur complement for a contact with positive transverse gap. -/
noncomputable def contactCurvature (A B : Mat J) : Mat J :=
  (B-A) - (B+A)*(B-A)⁻¹*(B+A)

/-- The shifted norming dilation is positive semidefinite. -/
theorem norm_dilation_gap_posSemidef (M : Mat I) (d : ℝ) (hd : ‖M‖ ≤ d) :
    (d • (1 : Mat (I ⊕ I)) - hermitianDilation M).PosSemidef := by
  apply nonneg_iff_posSemidef.mp
  apply sub_nonneg.mpr
  have h := (hermitianDilation_isHermitian M).isSelfAdjoint.le_algebraMap_norm_self
  rw [show ‖hermitianDilation M‖ = ‖M‖ from norm_hermitianDilation _, Algebra.algebraMap_eq_smul_one] at h
  exact h.trans (smul_le_smul_of_nonneg_right hd zero_le_one)

end UnitaryOrbitAmplification
