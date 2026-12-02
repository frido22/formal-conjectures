/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.RankOneInertia

/-! # The Gram form at two output sites on one bottleneck circle -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

local notation "Mat" J:arg => Matrix J J ℂ
variable {K J : Type*} [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]

/-- The coefficient of the off-diagonal Gram block after eliminating the zero input. -/
noncomputable def sharedTieFactor (d : ℝ) (b : ℂ) (F : Mat J) : Mat J :=
  star b • 1 - (d : ℂ) • Fᴴ

/-- The Schur complement of the Gram inequality for the two nonzero input sites. -/
noncomputable def sharedTieForm (d : ℝ) (b : ℂ) (H F G : Mat J) : Mat J :=
  let Q := sharedTieFactor d b F * H
  (d : ℂ) • (Fᴴ * H + Hᴴ * F) - Hᴴ * H -
    (((d^2 - ‖b‖^2)⁻¹ : ℝ) : ℂ) • (Qᴴ * (1 - G) * Q)

/-- The residual in coordinates with the common input site at zero. -/
noncomputable def sharedTieBlockResidual (d : ℝ) (b : ℂ) (H E : Mat J) (W : Mat (K ⊕ J)) :=
  fromBlocks (b • (1 : Mat K)) 0 0 ((d : ℂ) • E) * W - W * fromBlocks (0 : Mat K) 0 0 H


end UnitaryOrbitAmplification
