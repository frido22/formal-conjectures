/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Pencil
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-! # Hermitian dilation of a complex matrix -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix Filter Set NormedSpace
open scoped Matrix.Norms.L2Operator Topology

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The self-adjoint dilation as a real linear map. -/
def hermitianDilation : Mat I →ₗ[ℝ] Mat (I ⊕ I) where
  toFun M := fromBlocks (0 : Mat I) M Mᴴ 0
  map_add' M N := by simp [fromBlocks_add]
  map_smul' c M := by simp [fromBlocks_smul]

omit [Fintype I] [DecidableEq I] in
theorem hermitianDilation_isHermitian (M : Mat I) : (hermitianDilation M).IsHermitian := by
  change (fromBlocks (0 : Mat I) M Mᴴ 0)ᴴ = _
  simp [hermitianDilation, fromBlocks_conjTranspose]

end UnitaryOrbitAmplification
