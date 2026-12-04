/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Orbit
public import AmplificationProof.SpectralCompression

/-! # Finite certificates for a strict amplification gain -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The orbit distance is homogeneous under simultaneous complex scaling. -/
theorem orbitDist_smul (c : ℂ) (A B : Mat ι) :
    orbitDist (c • A) (c • B) = ‖c‖ * orbitDist A B := by
  simp only [orbitDist, mul_smul_comm, smul_mul_assoc, ← smul_sub, norm_smul,
    Real.mul_iInf_of_nonneg (norm_nonneg c)]

open scoped ComplexOrder

end UnitaryOrbitAmplification
