/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Multiplicity

/-! # Block coordinates for a shared bottleneck input in order three -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]

/-- Relabel a unitary's output and input coordinates independently. -/
def reindexUnitaryTrial (r c : J ≃ I) (U : unitaryGroup I ℂ) : unitaryGroup J ℂ :=
  ⟨U.val.submatrix r c, by
    apply mem_unitaryGroup_iff'.mpr
    change (U.val.submatrix r c)ᴴ * U.val.submatrix r c = 1
    rw [conjTranspose_submatrix, submatrix_mul_equiv, show U.valᴴ*U.val = 1 from U.property.1,
      submatrix_one_equiv]⟩

end UnitaryOrbitAmplification
