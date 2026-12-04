/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.PhysicalSpinInertia

/-! # Shifted sites of the four-dimensional real spin pencil -/

@[expose] public section

namespace UnitaryOrbitAmplification.RealFourSpin

open Matrix

/-- The scalar spectral site in real spin coordinates, shifted by a real cutoff. -/
noncomputable def site (K : Matrix Four Four ℂ) (z : ℂ) (t : ℝ) : Matrix Four Four ℂ :=
  K+(z • upper+(z • upper)ᴴ)+(t : ℂ) • 1

end UnitaryOrbitAmplification.RealFourSpin
