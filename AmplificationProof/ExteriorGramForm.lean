/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.SharedTieForm

/-! # A doubled Gram inequality for two exterior output sites -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

local notation "Mat" I:arg => Matrix I I ℂ
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

noncomputable def exteriorTop (H F : Mat I) : Mat I :=
  Fᴴ*H + Hᴴ*F - Hᴴ*H

noncomputable def exteriorCoupling (b : ℂ) (H F : Mat I) : Mat I :=
  (star b • 1 - Fᴴ)*H

/-- The auxiliary form after eliminating the exceptional output. -/
noncomputable def exteriorGramForm (r : ℝ) (b : ℂ) (H F G N : Mat I) : Mat (I ⊕ I) :=
  let T := fromCols (exteriorCoupling b H F) (-(1 : Mat I))
  fromBlocks (exteriorTop H F) 1 1 N -
    (((r^2-‖b‖^2)⁻¹ : ℝ) : ℂ) • (Tᴴ*(1-G)*T)

/-- The residual with the exceptional input at zero, exceptional output at
`b`, and all remaining output values contained in `E`. -/
noncomputable def exteriorBlockResidual (b : ℂ) (H E : Mat I) (W : Mat (K ⊕ I)) :=
  fromBlocks (b • (1 : Mat K)) 0 0 E * W - W * fromBlocks (0 : Mat K) 0 0 H

end UnitaryOrbitAmplification
