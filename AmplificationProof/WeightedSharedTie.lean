/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Module.RCLike.Extend
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import AmplificationProof.StrictGram

/-! # A shared tight row with unequal spectral multiplicities -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

local notation "Mat" ι:arg => Matrix ι ι ℂ

variable {K M N : Type*} [Fintype K] [DecidableEq K] [Fintype M] [DecidableEq M]
  [Fintype N] [DecidableEq N]

/-- A common complex translation preserves the orbit distance of diagonal lists. -/
theorem diagonal_orbitDist_sub_scalar {I : Type*} [Fintype I] [DecidableEq I]
    (a b : I → ℂ) (z : ℂ) :
    orbitDist (diagonal (fun i ↦ a i-z)) (diagonal (fun i ↦ b i-z)) =
      orbitDist (diagonal a) (diagonal b) := by
  unfold orbitDist
  congr 1
  funext U
  rw [← norm_intertwiner,← norm_intertwiner,← spectralResidual_eq,← spectralResidual_eq]
  congr 1
  ext i j
  simp [spectralResidual]

end UnitaryOrbitAmplification
